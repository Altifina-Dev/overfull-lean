import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One step of weighted triangle removal. A triangle is represented by its
three edges. The weights are fixed, including for triangles that cease to be
available. -/

namespace Overfull.TriangleRemoval
open Finset

variable {E : Type*} [DecidableEq E]

def available (F : Finset (Finset E)) (S : Finset E) := F.filter (· ⊆ S)

noncomputable def total (F : Finset (Finset E)) (w : Finset E → ℝ) (S : Finset E) :=
  ∑ r ∈ available F S, w r

noncomputable def weight (F : Finset (Finset E)) (w : Finset E → ℝ) (S : Finset E) (e : E) :=
  ∑ r ∈ F, if e ∈ r ∧ r.erase e ⊆ S then w r else 0

noncomputable def mean (F : Finset (Finset E)) (w : Finset E → ℝ) (S : Finset E)
    (X : Finset E → ℝ) := (∑ r ∈ available F S, w r * X r) / total F w S

variable (F : Finset (Finset E)) (w : Finset E → ℝ) (S : Finset E)

theorem mean_one (pos : 0 < total F w S) : mean F w S (fun _ => 1) = 1 := by
  unfold mean
  simp only [mul_one]
  exact div_self pos.ne'

theorem available_incidence {e : E} (inside : e ∈ S) :
    (∑ r ∈ available F S, if e ∈ r then w r else 0) = weight F w S e := by
  unfold available weight
  rw [sum_filter]
  apply sum_congr rfl
  intro r _
  by_cases he : e ∈ r
  · have iff : r.erase e ⊆ S ↔ r ⊆ S := by
      constructor
      · intro h a ha
        by_cases eq : a = e
        · exact eq ▸ inside
        · exact h (mem_erase.mpr ⟨eq,ha⟩)
      · intro h
        exact (erase_subset _ _).trans h
    simp [he,iff]
  · simp [he]

/-- Double counting gives three times the available mass. -/
theorem sum_weights (triangles : ∀ r ∈ F, r.card = 3) :
    ∑ e ∈ S, weight F w S e = 3 * total F w S := by
  calc
    _ = ∑ e ∈ S, ∑ r ∈ available F S, if e ∈ r then w r else 0 :=
      sum_congr rfl fun _ he => (available_incidence F w S he).symm
    _ = ∑ r ∈ available F S, ∑ e ∈ S, if e ∈ r then w r else 0 := sum_comm
    _ = ∑ r ∈ available F S, 3 * w r := by
      apply sum_congr rfl
      intro r hr
      obtain ⟨hF,hS⟩ := mem_filter.mp hr
      rw [← sum_filter]
      have eq : S.filter (· ∈ r) = r := by
        ext a
        exact mem_filter.trans ⟨And.right, fun h => ⟨hS h,h⟩⟩
      simp [eq,triangles r hF]
    _ = _ := (mul_sum ..).symm

/-- Removal probabilities are computed from the actual currently available
triangles, including after earlier deletions. -/
theorem prob_edge {e : E} (inside : e ∈ S) :
    mean F w S (fun r => if e ∈ r then 1 else 0) = weight F w S e / total F w S := by
  unfold mean
  simp only [mul_ite,mul_one,mul_zero]
  rw [available_incidence F w S inside]

theorem two_edges (linear : ∀ a ∈ F, ∀ b ∈ F, ∀ {x y : E}, x ≠ y →
    x ∈ a → x ∈ b → y ∈ a → y ∈ b → a = b)
    {cap : ℝ} (capPos : 0 ≤ cap) (maxWt : ∀ r ∈ F, w r ≤ cap) (pos : 0 < total F w S)
    {x y : E} (ne : x ≠ y) :
    mean F w S (fun r => if x ∈ r ∧ y ∈ r then 1 else 0) ≤ cap / total F w S := by
  unfold mean
  apply div_le_div_of_nonneg_right _ pos.le
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  let both := (available F S).filter (fun r => x ∈ r ∧ y ∈ r)
  change ∑ r ∈ both, w r ≤ cap
  by_cases h : both.Nonempty
  · obtain ⟨a,ha⟩ := h
    have s (r) (hr : r ∈ both) : r ∈ F ∧ x ∈ r ∧ y ∈ r :=
      ⟨(mem_filter.mp (mem_filter.mp hr).1).1,(mem_filter.mp hr).2⟩
    have only : both = {a} := by
      ext r
      constructor
      · intro hr
        exact mem_singleton.mpr (linear r (s r hr).1 a (s a ha).1 ne (s r hr).2.1 (s a ha).2.1
          (s r hr).2.2 (s a ha).2.2)
      · intro hr
        exact mem_singleton.mp hr ▸ ha
    simpa [only] using maxWt a (s a ha).1
  · simpa [not_nonempty_iff_eq_empty.mp h] using capPos

/-- The loss at a tracked edge is exactly the mass of its previously
counted triangles hit on another edge. The tracked edge itself may have
been removed. -/
theorem weight_loss (e : E) (r : Finset E) :
    weight F w S e - weight F w (S \ r) e =
      ∑ t ∈ F, if e ∈ t ∧ t.erase e ⊆ S ∧ ¬Disjoint (t.erase e) r then w t else 0 := by
  unfold weight
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  have iff : t.erase e ⊆ S \ r ↔ t.erase e ⊆ S ∧ Disjoint (t.erase e) r := by
    simp only [subset_iff,mem_sdiff,disjoint_left]
    aesop
  by_cases he : e ∈ t <;> by_cases hs : t.erase e ⊆ S <;> by_cases hd : Disjoint (t.erase e) r <;>
    simp [he,hs,hd,iff]

/-- The exact conditional expectation of the loss is the sum of the
probabilities that the next triangle meets the two other edges. -/
theorem mean_weight_loss (e : E) :
    mean F w S (fun r => weight F w S e - weight F w (S \ r) e) =
      ∑ t ∈ F, if e ∈ t ∧ t.erase e ⊆ S then
        w t * mean F w S (fun r => if Disjoint (t.erase e) r then 0 else 1) else 0 := by
  unfold mean
  simp_rw [weight_loss, mul_sum]
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro t _
  by_cases ht : e ∈ t ∧ t.erase e ⊆ S
  · simp only [ht]
    rw [← mul_div_assoc,div_eq_mul_inv, mul_sum]
    congr 1
    apply sum_congr rfl
    intro r _
    by_cases dis : Disjoint (t.erase e) r
    · simp [dis]
    · simp [dis,mul_comm]
  · simp only [ht,ite_false]
    have h (r : Finset E) : ¬(e ∈ t ∧ t.erase e ⊆ S ∧ ¬Disjoint (t.erase e) r) :=
      fun h => ht ⟨h.1,h.2.1⟩
    simp [h]

/-- On a live history the total available mass and the probability of
removing each remaining edge are controlled by the maximum tracking error.
Here n is the current number of edges and z is the target value s². -/
theorem probabilities {n z ε : ℝ} (hn : 0 < n) (hz : 0 < z)
    (size : (S.card : ℝ) = n) (triangles : ∀ r ∈ F, r.card = 3)
    (close : ∀ e ∈ S, |weight F w S e - z| ≤ ε) (live : ε ≤ z/2) :
    n*z/6 ≤ total F w S ∧ 0 < total F w S ∧
    ∀ e ∈ S, |mean F w S (fun t => if e ∈ t then 1 else 0) - 3/n| ≤ 12*ε/(n*z) := by
  have sumBound := (abs_sum_le_sum_abs (fun e => weight F w S e - z) S).trans
    (sum_le_sum (fun e he => close e he))
  rw [sum_sub_distrib,sum_weights F w S triangles] at sumBound
  simp only [sum_const,nsmul_eq_mul,size] at sumBound
  have lo := (abs_le.mp sumBound).1
  have minTot : n*z/6 ≤ total F w S := by linarith [mul_le_mul_of_nonneg_left live hn.le]
  have ht : 0 < total F w S := lt_of_lt_of_le (by positivity) minTot
  refine ⟨minTot,ht,?_⟩
  intro e he
  let a := weight F w S e
  let T := total F w S
  have hε := (abs_nonneg _).trans (close e he)
  have upper : |n*a - 3*T| ≤ 2*(n*ε) := calc
    _ = |n*(a-z) - (3*T-n*z)| := by congr 1; ring
    _ ≤ |n*(a-z)| + |3*T-n*z| := abs_sub _ _
    _ ≤ n*ε + n*ε := add_le_add (by rw [abs_mul,abs_of_pos hn]
                                    exact mul_le_mul_of_nonneg_left (close e he) hn.le) sumBound
    _ = _ := by ring
  rw [prob_edge F w S he]
  change |a/T-3/n| ≤ _
  have nonzero : T ≠ 0 := ht.ne'
  have eq : a/T-3/n = (n*a-3*T)/(n*T) := by field_simp
  rw [eq,abs_div,abs_of_pos (mul_pos hn ht)]
  have lb : n*(n*z/6) ≤ n*T := mul_le_mul_of_nonneg_left minTot hn.le
  calc
    _ ≤ (2*(n*ε))/(n*T) := div_le_div_of_nonneg_right upper (mul_pos hn ht).le
    _ ≤ (2*(n*ε))/(n*(n*z/6)) := div_le_div_of_nonneg_left (by positivity) (by positivity) lb
    _ = _ := by field_simp; ring

/-- Centering an actual bounded decrease gives zero mean. Its variance
is bounded by the maximum possible decrease times its mean. -/
theorem centered_decrease (cap : ℝ) (X : Finset E → ℝ)
    (nonneg : ∀ t ∈ available F S, 0 ≤ w t) (ht : 0 < total F w S)
    (rangeX : ∀ t ∈ available F S, 0 ≤ X t ∧ X t ≤ cap) :
    let μ := mean F w S X
    mean F w S (fun t => X t - μ) = 0 ∧
    mean F w S (fun t => (X t - μ)^2) ≤ cap*μ ∧
    ∀ t ∈ available F S, |X t - μ| ≤ cap := by
  intro μ
  let A := available F S
  let T := total F w S
  have tot : (∑ t ∈ A, w t) = T := rfl
  have μid : (∑ t ∈ A, w t * X t) = μ*T := (div_mul_cancel₀ _ ht.ne').symm
  have μpos : 0 ≤ μ := div_nonneg (sum_nonneg (fun t h => mul_nonneg (nonneg t h) (rangeX t h).1)) ht.le
  have μle : μ ≤ cap := by
    apply (div_le_iff₀ ht).mpr
    calc
      _ ≤ ∑ t ∈ A, w t*cap := sum_le_sum fun t h => mul_le_mul_of_nonneg_left (rangeX t h).2 (nonneg t h)
      _ = _ := by rw [← sum_mul,tot,mul_comm]
  refine ⟨?_,?_,?_⟩
  · unfold mean
    change (∑ t ∈ A, w t*(X t - μ))/T = 0
    simp only [mul_sub,sum_sub_distrib,← sum_mul,μid,tot,mul_comm,sub_self,zero_div]
  · change (∑ t ∈ A, w t*(X t-μ)^2)/T ≤ cap*μ
    apply (div_le_iff₀ ht).mpr
    calc
      _ ≤ ∑ t ∈ A, ((cap-2*μ)*(w t*X t) + w t*μ^2) := by
        apply sum_le_sum
        intro t h
        have lim := mul_le_mul_of_nonneg_left (rangeX t h).2 (mul_nonneg (nonneg t h) (rangeX t h).1)
        linarith only [lim]
      _ = (cap-2*μ)*(μ*T) + T*μ^2 := by rw [sum_add_distrib,← mul_sum,← sum_mul,μid,tot]
      _ ≤ cap*μ*T := by nlinarith only [mul_nonneg ht.le (sq_nonneg μ)]
  · intro t h
    exact abs_le.mpr ⟨by linarith [(rangeX t h).1], by linarith [(rangeX t h).2]⟩

theorem union_probability (a b : E) :
    mean F w S (fun r => if Disjoint ({a,b} : Finset E) r then 0 else 1) =
      mean F w S (fun r => if a ∈ r then 1 else 0) +
      mean F w S (fun r => if b ∈ r then 1 else 0) -
      mean F w S (fun r => if a ∈ r ∧ b ∈ r then 1 else 0) := by
  unfold mean
  rw [← add_div,← sub_div,← sum_add_distrib,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro r _
  by_cases ha : a ∈ r <;> by_cases hb : b ∈ r <;> simp [ha,hb]

/-- Summing the inclusion--exclusion bound for the two other edges gives
the drift at every tracked edge, even one removed in an earlier round. -/
theorem loss_drift (e : E) {p δ θ : ℝ} (hθ : 0 ≤ θ)
    (triangles : ∀ r ∈ F, r.card = 3) (nonneg : ∀ r ∈ F, 0 ≤ w r)
    (singles : ∀ a ∈ S, |mean F w S (fun r => if a ∈ r then 1 else 0)-p| ≤ δ)
    (pairs : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      let v := mean F w S (fun r => if a ∈ r ∧ b ∈ r then 1 else 0)
      0 ≤ v ∧ v ≤ θ) :
    |mean F w S (fun r => weight F w S e - weight F w (S \ r) e) - 2*p*weight F w S e| ≤
      (2*δ+θ)*weight F w S e := by
  rw [mean_weight_loss,weight,mul_sum,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro t ht
  by_cases test : e ∈ t ∧ t.erase e ⊆ S
  · have n : (t.erase e).card = 2 := by rw [card_erase_of_mem test.1,triangles t ht]
    obtain ⟨a,b,ne,set⟩ := card_eq_two.mp n
    have ha : a ∈ S := test.2 (set ▸ mem_insert_self _ _)
    have hb : b ∈ S := test.2 (set ▸ mem_insert_of_mem (mem_singleton_self _))
    let H := mean F w S (fun r => if Disjoint ({a,b} : Finset E) r then 0 else 1)
    have hu := union_probability F w S a b
    change H = _ at hu
    obtain ⟨aLo,aHi⟩ := abs_le.mp (singles a ha)
    obtain ⟨bLo,bHi⟩ := abs_le.mp (singles b hb)
    obtain ⟨pLo,pHi⟩ := pairs a ha b hb ne
    have stab : |H-2*p| ≤ 2*δ+θ := abs_le.mpr ⟨by linarith,by linarith⟩
    simp only [test]
    rw [set]
    change |w t*H - 2*p*w t| ≤ _
    rw [mul_comm (2*p),← mul_sub,abs_mul,abs_of_nonneg (nonneg t ht),mul_comm (2*δ+θ)]
    exact mul_le_mul_of_nonneg_left stab (nonneg t ht)
  · simp [test]

/-- The maximum possible single-step loss at a tracked edge is at most
three times the maximum triangle weight. A triangle causing a loss has a
distinct witness among the three removed edges. -/
theorem loss_bound (e : E) {r : Finset E} (hsize : r.card = 3)
    (linear : ∀ a ∈ F, ∀ b ∈ F, ∀ {x y : E}, x ≠ y →
      x ∈ a → x ∈ b → y ∈ a → y ∈ b → a = b)
    {cap : ℝ} (positive : 0 ≤ cap) (bounds : ∀ t ∈ F, 0 ≤ w t ∧ w t ≤ cap) :
    0 ≤ weight F w S e-weight F w (S \ r) e ∧
      weight F w S e-weight F w (S \ r) e ≤ 3*cap := by
  classical
  rw [weight_loss,← sum_filter]
  let T := F.filter (fun t => e ∈ t ∧ t.erase e ⊆ S ∧ ¬Disjoint (t.erase e) r)
  change 0 ≤ ∑ t ∈ T, w t ∧ ∑ t ∈ T, w t ≤ 3*cap
  have hit (t : Finset E) (ht : t ∈ T) : ∃ a, a ∈ t.erase e ∧ a ∈ r :=
    not_disjoint_iff.mp (mem_filter.mp ht).2.2.2
  let chosen (t : T) : r := ⟨(hit t t.property).choose,(hit t t.property).choose_spec.2⟩
  have inj : Function.Injective chosen := by
      rintro ⟨t,ht⟩ ⟨u,hu⟩ eq
      obtain ⟨htF,het,_,_⟩ := mem_filter.mp ht
      obtain ⟨huF,heu,_,_⟩ := mem_filter.mp hu
      have ht' := mem_erase.mp (hit t ht).choose_spec.1
      have hu' := mem_erase.mp (hit u hu).choose_spec.1
      apply Subtype.ext
      apply linear t htF u huF (Ne.symm ht'.1) het heu ht'.2
      have heq : (hit t ht).choose = (hit u hu).choose := congrArg Subtype.val eq
      rw [heq]
      exact hu'.2
  have bound : T.card ≤ r.card := by simpa using Fintype.card_le_of_injective chosen inj
  refine ⟨sum_nonneg (fun t h => (bounds t (mem_filter.mp h).1).1),?_⟩
  calc
    _ ≤ ∑ _t ∈ T, cap := sum_le_sum (fun t h => (bounds t (mem_filter.mp h).1).2)
    _ = (T.card : ℝ)*cap := by simp
    _ ≤ 3*cap := by apply mul_le_mul_of_nonneg_right _ positive; exact_mod_cast bound.trans_eq hsize

end Overfull.TriangleRemoval
