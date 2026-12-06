import Overfull.V64ColorRounding
import Overfull.V64Obstructions
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-! Rounding a finite circulation to integral arc flows within the floor
and ceiling of every input flow. Incidences count parallel arcs separately. -/

namespace Overfull.V64.CirculationRounding

open Finset Overfull.V64.ColorRounding
open scoped Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Multigraph V E)

/-- The ordered ends of a labeled edge serve as tail and head. -/
def incidence (e : E) (v : V) : ℤ :=
  (if (G.ends e).2 = v then 1 else 0) - (if (G.ends e).1 = v then 1 else 0)

noncomputable def divergence (x : E → ℝ) (v : V) : ℝ :=
  ∑ e, x e * (incidence G e v : ℝ)

omit [Fintype V] [Fintype E] [DecidableEq E] in
private theorem at_zero {e : E} {v : V} (h : ¬ G.Incident v e) : incidence G e v = 0 := by
  simp only [Multigraph.Incident, not_or] at h
  simp [incidence, Ne.symm h.1, Ne.symm h.2]

omit [Fintype V] [Fintype E] [DecidableEq E] in
private theorem at_end {e : E} {v : V} (h : G.Incident v e) :
    incidence G e v = 1 ∨ incidence G e v = -1 := by
  have ne := G.loopless e
  rcases h with rfl|rfl <;> simp [incidence,ne,Ne.symm ne]

omit [Fintype V] [DecidableEq E] in
private theorem div_diff (x y : E → ℝ) (v : V) :
    divergence G (fun e => x e-y e) v = divergence G x v-divergence G y v := by
  simp [divergence, sub_mul, sum_sub_distrib]

omit [DecidableEq E] in
private theorem div_sum (x : E → ℝ) : ∑ v, divergence G x v = 0 := by
  unfold divergence
  rw [sum_comm]
  apply sum_eq_zero
  intro e _
  simp [← mul_sum, incidence, sum_sub_distrib]

omit [Fintype V] [DecidableEq E] in
private theorem fractional_degree (x : E → ℝ) (box : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (integral : ∀ v, ∃ z : ℤ, divergence G x v = z) (v : V) :
    ((fractional x).filter (G.Incident v)).card ≠ 1 := by
  classical
  intro single
  obtain ⟨e,he⟩ := card_eq_one.mp single
  have mem : e ∈ (fractional x).filter (G.Incident v) := he ▸ mem_singleton_self e
  have frac := (mem_filter.mp (mem_filter.mp mem).1).2
  let z (f : E) : ℤ := if x f = 1 then 1 else 0
  have rest (f : E) (ne : f ≠ e) : (x f-(z f : ℝ))*(incidence G f v : ℝ) = 0 := by
    by_cases h : G.Incident v f
    · have off : f ∉ fractional x := by
        intro hf
        have eq := mem_filter.mpr ⟨hf,h⟩
        rw [he,mem_singleton] at eq
        exact ne eq
      have bb := box f
      simp only [fractional,mem_filter,mem_univ,true_and,not_and] at off
      by_cases endp : x f = 1
      · simp [z,endp]
      · have zero : x f = 0 := by
          by_contra h'
          exact off (lt_of_le_of_ne bb.1 (Ne.symm h')) (lt_of_le_of_ne bb.2 endp)
        simp [z,zero]
    · simp [at_zero G h]
  have sum : divergence G (fun f => x f-z f) v = x e*(incidence G e v : ℝ) := by
    unfold divergence
    rw [sum_eq_single e (fun f _ ne => rest f ne) (by simp)]
    have ne : x e ≠ 1 := frac.2.ne
    simp [z,ne]
  have integer : divergence G (fun f => z f) v = ((∑ f, z f*incidence G f v : ℤ) : ℝ) := by
    simp [divergence]
  obtain ⟨n,hn⟩ := integral v
  rw [div_diff,hn,integer] at sum
  have absurd (k : ℤ) (eq : (k : ℝ) = x e) : False := by
    have low : (0:ℤ) < k := by exact_mod_cast (show (0:ℝ) < k by rw [eq]; exact frac.1)
    have high : k < (1:ℤ) := by exact_mod_cast (show (k:ℝ) < 1 by rw [eq]; exact frac.2)
    omega
  rcases at_end G (mem_filter.mp mem).2 with one | neg
  · apply absurd (n - ∑ f, z f*incidence G f v)
    simpa [one] using sum
  · apply absurd ((∑ f, z f*incidence G f v)-n)
    simp [neg] at sum
    push_cast
    linarith

private theorem perturbation (x : E → ℝ) (box : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (integral : ∀ v, ∃ z : ℤ, divergence G x v = z) (ne : (fractional x).Nonempty) :
    ∃ g : E → ℝ, (∀ e, g e ≠ 0 → e ∈ fractional x) ∧ (∃ e, g e ≠ 0) ∧
      ∀ v, divergence G g v = 0 := by
  classical
  let F := fractional x
  let H := G.onEdges F
  let A := univ.filter fun v => 0 < H.degree v
  have size (v : V) : H.degree v = (F.filter (G.Incident v)).card := by
    let eqv : H.incidentEdges v ≃ F.filter (G.Incident v) :=
      { toFun := fun e => ⟨e.val.val, mem_filter.mpr ⟨e.val.property,H.mem_incidentEdges.mp e.property⟩⟩
        invFun := fun e => ⟨⟨e.val,(mem_filter.mp e.property).1⟩,
          H.mem_incidentEdges.mpr (mem_filter.mp e.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa only [Multigraph.degree, Fintype.card_coe] using Fintype.card_congr eqv
  have active {e : E} (he : e ∈ F) {v : V} (hv : G.Incident v e) : v ∈ A :=
    mem_filter.mpr ⟨mem_univ _,(size v).symm ▸ card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hv⟩⟩⟩
  have degrees (v : V) (hv : v ∈ A) : 2 ≤ H.degree v := by
    have p := (mem_filter.mp hv).2
    change 0 < H.degree v at p
    have n := fractional_degree G x box integral v
    rw [size] at p ⊢
    change (F.filter (G.Incident v)).card ≠ 1 at n
    omega
  have enough : A.card ≤ F.card := by
    have row : A.card*2 ≤ ∑ v, H.degree v := calc
      _ = ∑ _v ∈ A, 2 := by simp
      _ ≤ ∑ v ∈ A, H.degree v := sum_le_sum degrees
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ A) (by simp)
    rw [H.sum_degree,Fintype.card_coe] at row
    omega
  obtain ⟨e,he⟩ := ne
  let z := (G.ends e).1
  have hz : z ∈ A := active he (Or.inl rfl)
  let B := A.erase z
  let col (f : F) (v : B) : ℝ := incidence G f.val v.val
  have dep : ¬ LinearIndependent ℝ col := by
    intro ind
    have dim := ind.fintype_card_le_finrank
    have dim' : F.card ≤ B.card := by simpa [Module.finrank_pi_fintype] using dim
    have lt : B.card < A.card := card_lt_card (erase_ssubset hz)
    omega
  obtain ⟨d,kernel,i,nonzero⟩ := Fintype.not_linearIndependent_iff.mp dep
  let g (f : E) := if hf : f ∈ F then d ⟨f,hf⟩ else 0
  have support (f : E) (hf : g f ≠ 0) : f ∈ F := by by_contra hn; exact hf (dite_eq_right hn)
  have eq (f : F) : g f.val = d f := dite_eq_left f.property
  have atB (v : B) : divergence G g v.val = 0 := by
    have h := congrFun kernel v
    calc
      _ = ∑ f ∈ F, g f*(incidence G f v.val : ℝ) :=
        (sum_subset (subset_univ _) fun f _ hf => by simp [g,hf]).symm
      _ = ∑ f : F, d f * col f v := by rw [← sum_coe_sort F]; simp only [eq,col]
      _ = 0 := by simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h
  have away (v : V) (vne : v ≠ z) : divergence G g v = 0 := by
    by_cases hv : v ∈ A
    · exact atB ⟨v,mem_erase.mpr ⟨vne,hv⟩⟩
    · apply sum_eq_zero
      intro f _
      by_cases hg : g f = 0
      · simp [hg]
      · have na : ¬ G.Incident v f := fun inc => hv (active (support f hg) inc)
        simp [at_zero G na]
  refine ⟨g,support,⟨i.val,(eq i).trans_ne nonzero⟩,?_⟩
  intro v
  by_cases hv : v = z
  · subst v
    have all := div_sum G g
    rwa [sum_eq_single z (fun w _ nw => away w nw) (by simp)] at all
  · exact away v hv

open private move_to_boundary from Overfull.V64ColorRounding

/-- Round a flow in the unit cube with integral divergence, preserving every
divergence exactly and fixing every original boundary coordinate. -/
theorem round_unit (p : E → ℝ) (bp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (integral : ∀ v, ∃ z : ℤ, divergence G p v = z) :
    ∃ y : E → ℝ, (∀ e, y e = 0 ∨ y e = 1) ∧ (∀ e ∉ fractional p, y e = p e) ∧
      ∀ v, divergence G y v = divergence G p v := by
  classical
  let Good (n : ℕ) := ∃ x : E → ℝ, (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
    (∀ e ∉ fractional p, x e = p e) ∧ (∀ v, divergence G x v = divergence G p v) ∧
      (fractional x).card = n
  have someGood : ∃ n, Good n := ⟨_,p,bp,fun _ _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨x,box,fix,div,count⟩ := Nat.find_spec someGood
  refine ⟨x,?_,fix,div⟩
  intro e
  by_contra! h
  have bb := box e
  have hf : e ∈ fractional x := mem_filter.mpr ⟨mem_univ _,
    lt_of_le_of_ne bb.1 (Ne.symm h.1),lt_of_le_of_ne bb.2 h.2⟩
  obtain ⟨g,support,ne,null⟩ := perturbation G x box (fun v => div v ▸ integral v) ⟨e,hf⟩
  obtain ⟨t,valid,less⟩ := move_to_boundary x g box support ne
  let y (f : E) := x f+t*g f
  have fixed (f : E) (hf : f ∉ fractional p) : y f = p f := by
    have zero : g f = 0 := by
      by_contra h'
      have frac := (mem_filter.mp (support f h')).2
      rw [fix f hf] at frac
      exact hf (mem_filter.mpr ⟨mem_univ _,frac⟩)
    simp [y, zero, fix f hf]
  have same (v : V) : divergence G y v = divergence G p v := by
    calc
      _ = divergence G x v + t*divergence G g v := by simp [divergence,y,add_mul,mul_assoc,sum_add_distrib,mul_sum]
      _ = _ := by simp [div v, null v]
  have least := Nat.find_min' someGood (show Good _ from ⟨y,valid,fixed,same,rfl⟩)
  have strict := card_lt_card less
  change (fractional y).card < (fractional x).card at strict
  omega

/-- An integral circulation within the floor and ceiling of every input
flow. The graph may contain parallel arcs with either orientation. -/
theorem round_circulation (x : E → ℝ) (conservation : ∀ v, divergence G x v = 0) :
    ∃ n : E → ℤ, (∀ e, ⌊x e⌋ ≤ n e ∧ n e ≤ ⌈x e⌉) ∧
      ∀ v, ∑ e, n e * incidence G e v = 0 := by
  classical
  let l (e : E) := ⌊x e⌋
  let p (e : E) := x e - (l e : ℝ)
  have pos (e : E) : 0 ≤ p e := sub_nonneg.mpr (Int.floor_le _)
  have up (e : E) : p e < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
  have div_l (v : V) : divergence G (fun e => l e) v = ((∑ e, l e*incidence G e v : ℤ) : ℝ) := by
    simp [divergence]
  have integral (v : V) : ∃ k : ℤ, divergence G p v = k := by
    refine ⟨-(∑ e, l e*incidence G e v),?_⟩
    dsimp only [p]
    rw [div_diff,conservation,div_l,zero_sub,Int.cast_neg]
  obtain ⟨y,bit,fix,same⟩ := round_unit G p (fun e => ⟨pos e,(up e).le⟩) integral
  let n (e : E) := l e + if y e = 0 then 0 else 1
  have repr (e : E) : (n e : ℝ) = l e + y e := by
    rcases bit e with h|h <;> simp [n,h]
  refine ⟨n,?_,?_⟩
  · intro e
    by_cases zero : y e = 0
    · simpa [n,l,zero] using Int.floor_le_ceil (x e)
    · have diff : p e ≠ 0 := by
        intro hz
        have off : e ∉ fractional p := by simp [fractional,hz]
        exact zero ((fix e off).trans hz)
      have lower : (l e : ℝ) < x e := by have := lt_of_le_of_ne (pos e) (Ne.symm diff); dsimp [p] at this; linarith
      have strict : l e < ⌈x e⌉ := by exact_mod_cast lower.trans_le (Int.le_ceil _)
      simp [n,l,zero] at strict ⊢
      omega
  · intro v
    have div := same v
    dsimp only [p] at div
    rw [div_diff,conservation,zero_sub] at div
    have realEq : (∑ e, ((n e : ℤ):ℝ)*(incidence G e v : ℝ)) = 0 := by
      simp only [repr,add_mul,sum_add_distrib]
      change divergence G (fun e => l e) v + divergence G y v = 0
      rw [div,add_neg_cancel]
    exact_mod_cast realEq

end Overfull.V64.CirculationRounding
