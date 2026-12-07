import Overfull.ContractCircuit
import Overfull.V64Multigraph
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The slack of the quotient and of its uncolored remainder, in the
completion of the proof of Theorem 4.1 (TeX lines 2452–2520).

For an edge cut `B` of the labels and a forbidden part `Z` the manuscript
writes `σ(D) = |B ∩ E(D)| - 2|Z ∩ B ∩ E(D)|` for the slack on a subgraph `D`
of the quotient `Q`. This is `ContractCircuit.slack`, with the edge cut given
by a side function on the labels and the part by a port. The statements of
this file are about an arbitrary forbidden system `A` with a finite edge
type, whose set of all edges plays the role of `Q`, and a set `H` of edges,
the uncolored remainder. What the earlier parts of the proof provide appears
as hypotheses. -/

namespace Overfull.V64

open Finset ContractCircuit
open scoped Classical

namespace Forbidden

variable {X P E : Type*}

/-- The edge `e` belongs to the edge cut of the labels given by `side`. -/
def Crossing (A : System X P E) (side : X → Bool) (e : E) : Prop :=
  side (A.left e).1 ≠ side (A.right e).1

theorem slack_finset (A : System X P E) (S : Finset E) (side : X → Bool) (m : E → Bool) :
    slack A S.val side m =
      ∑ e ∈ S, score (side (A.left e).1) (side (A.right e).1) (m e) := rfl

/-- The slack in the form of the manuscript (TeX line 2454):
`σ(D) = |B ∩ E(D)| - 2|Z ∩ B ∩ E(D)|`. -/
theorem slack_eq_cut (A : System X P E) (S : Finset E) (side : X → Bool) (m : E → Bool) :
    slack A S.val side m = ((S.filter (Crossing A side)).card : ℤ) -
      2 * ((S.filter fun e => Crossing A side e ∧ m e = true).card : ℤ) := by
  rw [slack_finset,card_filter,card_filter]
  push_cast
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  by_cases c : Crossing A side e
  · have ne : ¬ side (A.left e).1 = side (A.right e).1 := c
    by_cases mk : m e = true
    · rw [ite_eq_left c,ite_eq_left (And.intro c mk)]
      unfold score
      rw [ite_eq_right ne,mk]
      rfl
    · rw [ite_eq_left c,ite_eq_right fun h => mk h.2]
      unfold score
      rw [ite_eq_right ne,Bool.eq_false_iff.mpr mk]
      rfl
  · have eq : side (A.left e).1 = side (A.right e).1 := by
      by_contra h
      exact c h
    rw [ite_eq_right c,ite_eq_right fun h => c h.1]
    unfold score
    rw [ite_eq_left eq]
    rfl

/-- The remainder is Eulerian (TeX lines 2473–2475): "Consequently `Q` is
Eulerian, and so is `H` after removing the augmented realized classes." If
the set of all edges and the set of removed edges are Eulerian, then so is
the set of remaining edges. -/
theorem evenCuts_remainder [Fintype E] (A : System X P E) (H : Finset E)
    (all : EvenCuts A univ.val) (removed : EvenCuts A (univ \ H).val) : EvenCuts A H.val := by
  intro side
  have a := all side
  have r := removed side
  have split : slack A univ.val side (fun _ => false) =
      slack A (univ \ H).val side (fun _ => false) + slack A H.val side (fun _ => false) := by
    rw [slack_finset,slack_finset,slack_finset]
    exact (sum_sdiff (subset_univ H)).symm
  rw [split] at a
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := r
  exact ⟨x - y,by omega⟩

/-- The slack of a matching is nonnegative (TeX lines 2462–2463): "Each edge
cut of that image has even size, and at most one crossing edge belongs to
`Z`, giving `σ(M) ≥ 0`." -/
theorem slack_nonneg_of_matching (A : System X P E) (S : Finset E) (even : EvenCuts A S.val)
    (p : Port X P)
    (one : ∀ e ∈ S, ∀ e' ∈ S, portMark A p e = true → portMark A p e' = true → e = e')
    (side : X → Bool) : 0 ≤ slack A S.val side (portMark A p) := by
  have evenCut := even side
  rw [slack_eq_cut] at evenCut ⊢
  have none : (S.filter fun e => Crossing A side e ∧ (fun _ : E => false) e = true) = ∅ := by
    rw [filter_eq_empty_iff]
    intro e _ h
    exact Bool.false_ne_true h.2
  rw [none,card_empty] at evenCut
  have few : (S.filter fun e => Crossing A side e ∧ portMark A p e = true).card ≤ 1 := by
    rw [card_le_one]
    intro e he e' he'
    exact one e (mem_filter.mp he).1 e' (mem_filter.mp he').1 (mem_filter.mp he).2.2
      (mem_filter.mp he').2.2
  have sub : (S.filter fun e => Crossing A side e ∧ portMark A p e = true).card ≤
      (S.filter (Crossing A side)).card :=
    card_le_card fun e he => mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.1⟩
  obtain ⟨z,hz⟩ := evenCut
  omega

/-- The expected slack of the sampled matchings (TeX lines 2463–2469): "Each
edge has inclusion probability `1/Δ`. Summing its contribution to the two
terms defining the slack gives `E σ(M) = |B|/Δ - 2|Z ∩ B|/Δ = σ(Q)/Δ`." -/
theorem expected_slack [Fintype E] {ι : Type*} [Fintype ι] (A : System X P E)
    (M : ι → Finset E) (pr : ι → ℝ) {D : ℝ}
    (uniform : ∀ e, ∑ i, (if e ∈ M i then pr i else 0) = 1 / D) (side : X → Bool)
    (m : E → Bool) :
    ∑ i, pr i * (slack A (M i).val side m : ℝ) = (slack A univ.val side m : ℝ) / D := by
  obtain ⟨f,hf⟩ : ∃ f : E → ℝ,
      f = fun e => ((score (side (A.left e).1) (side (A.right e).1) (m e) : ℤ) : ℝ) := ⟨_,rfl⟩
  have cast (S : Finset E) : (slack A S.val side m : ℝ) = ∑ e ∈ S, f e := by
    rw [slack_finset,hf]
    push_cast
    rfl
  have step (i : ι) : pr i * (slack A (M i).val side m : ℝ) =
      ∑ e, (if e ∈ M i then pr i else 0) * f e := by
    rw [cast,mul_sum]
    have term : ∀ e, (if e ∈ M i then pr i else 0) * f e =
        if e ∈ M i then pr i * f e else 0 := by
      intro e
      rw [ite_mul,zero_mul]
    rw [sum_congr rfl (fun e _ => term e),sum_ite_mem,univ_inter]
  have inner (e : E) : ∑ i, (if e ∈ M i then pr i else 0) * f e = f e / D := by
    rw [← sum_mul,uniform e]
    ring
  rw [sum_congr rfl (fun i _ => step i),sum_comm,sum_congr rfl (fun e _ => inner e),cast,
    div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro e _
  rw [div_eq_mul_inv]

/-- The quotient is admissible: its slack is `Δ` times the expected slack of
the sampled matchings, which is nonnegative (TeX lines 2462–2469). -/
theorem admissible_of_matchings [Fintype E] {ι : Type*} [Fintype ι] (A : System X P E)
    (M : ι → Finset E) (pr : ι → ℝ) {D : ℝ} (hD : 0 < D) (nonneg : ∀ i, 0 ≤ pr i)
    (uniform : ∀ e, ∑ i, (if e ∈ M i then pr i else 0) = 1 / D)
    (matchings : ∀ i side p, 0 ≤ slack A (M i).val side (portMark A p)) :
    Admissible A univ.val := by
  intro side p
  have exp := expected_slack A M pr uniform side (portMark A p)
  have sum : 0 ≤ ∑ i, pr i * (slack A (M i).val side (portMark A p) : ℝ) :=
    sum_nonneg fun i _ => mul_nonneg (nonneg i) (by exact_mod_cast matchings i side p)
  rw [exp] at sum
  have real : (0 : ℝ) ≤ (slack A univ.val side (portMark A p) : ℝ) := by
    by_contra neg
    push Not at neg
    have h := div_neg_of_neg_of_pos neg hD
    linarith
  exact_mod_cast real

/-- The records (TeX lines 2477–2488). A retained sample `i` has a record
`record i`, a discarded one has none, and `b T` is the probability of the
record `T`. "Its slack `σ_T` is nonnegative, since it is an augmented
matching, and `σ_T ≤ σ(M)` in the corresponding sampled matching … Discarded
samples also have nonnegative slack. Consequently `∑_T b_T σ_T ≤ E σ(M)`." -/
theorem records_slack_le {ι R : Type*} [Fintype ι] [Fintype R] (pr : ι → ℝ)
    (nonneg : ∀ i, 0 ≤ pr i) (record : ι → Option R) (σM : ι → ℝ) (σT b : R → ℝ)
    (hb : ∀ T, b T = ∑ i, if record i = some T then pr i else 0)
    (retained : ∀ i T, record i = some T → σT T ≤ σM i)
    (discarded : ∀ i, record i = none → 0 ≤ σM i) :
    ∑ T, b T * σT T ≤ ∑ i, pr i * σM i := by
  have swap : ∑ T, b T * σT T =
      ∑ i, ∑ T, (if record i = some T then pr i else 0) * σT T := by
    rw [sum_comm]
    apply sum_congr rfl
    intro T _
    rw [hb T,sum_mul]
  rw [swap]
  apply sum_le_sum
  intro i _
  obtain h | ⟨T₀,h⟩ : record i = none ∨ ∃ T₀, record i = some T₀ := by
    cases record i with
    | none => exact Or.inl rfl
    | some T => exact Or.inr ⟨T,rfl⟩
  · have zero : ∑ T, (if record i = some T then pr i else 0) * σT T = 0 := by
      apply sum_eq_zero
      intro T _
      rw [ite_eq_right fun eq => Option.some_ne_none T (eq.symm.trans h),zero_mul]
    rw [zero]
    exact mul_nonneg (nonneg i) (discarded i h)
  · have single : ∑ T, (if record i = some T then pr i else 0) * σT T = pr i * σT T₀ := by
      rw [sum_eq_single T₀]
      · rw [ite_eq_left h]
      · intro T _ ne
        rw [ite_eq_right fun eq => ne (Option.some.inj (eq.symm.trans h)),zero_mul]
      · intro out
        exact (out (mem_univ T₀)).elim
    rw [single]
    exact mul_le_mul_of_nonneg_left (retained i T₀ h) (nonneg i)

/-- The slack of the remainder for a part from `W` or from an auxiliary
vertex (TeX lines 2489–2495): "Writing `h_T` for the number of colors taken,
including zero on the unused records, gives
`σ(H) = σ(Q) - ∑_T h_T σ_T ≥ σ(Q) - (1-θ)Δ ∑_T b_T σ_T ≥ θ σ(Q)`." -/
theorem remainder_slack_ge {R : Type*} [Fintype R] {σQ σH θ Δ : ℝ} (b h σT : R → ℝ)
    (hθ : θ ≤ 1) (hΔ : 0 < Δ) (σTnonneg : ∀ T, 0 ≤ σT T)
    (colors : ∀ T, h T ≤ (1 - θ) * Δ * b T) (removed : σH = σQ - ∑ T, h T * σT T)
    (records : ∑ T, b T * σT T ≤ σQ / Δ) : θ * σQ ≤ σH := by
  have step : ∑ T, h T * σT T ≤ (1 - θ) * Δ * ∑ T, b T * σT T := by
    rw [mul_sum]
    apply sum_le_sum
    intro T _
    have le := mul_le_mul_of_nonneg_right (colors T) (σTnonneg T)
    linarith
  have bound : (1 - θ) * Δ * ∑ T, b T * σT T ≤ (1 - θ) * σQ := by
    have nn : 0 ≤ (1 - θ) * Δ := mul_nonneg (by linarith) hΔ.le
    calc (1 - θ) * Δ * ∑ T, b T * σT T ≤ (1 - θ) * Δ * (σQ / Δ) :=
          mul_le_mul_of_nonneg_left records nn
      _ = (1 - θ) * σQ := by field_simp
  rw [removed]
  linarith

/-- Retention on every edge cut (TeX lines 2497–2504). The edges of `Q` are
divided into classes: the categories, the auxiliary types, and the single
crossing edges inside `W`. "Each category and each auxiliary type lies wholly
in an edge cut or is disjoint from it, because its endpoint labels are fixed.
Summing these bounds, together with the full retention of crossing edges
inside `W`, gives `|B ∩ E(H)| ≥ θ|B|` for every edge cut `B`." -/
theorem cut_retention [Fintype E] {K : Type*} [Fintype K] (A : System X P E) (H : Finset E)
    {θ : ℝ} (cls : E → K)
    (whole : ∀ side e e', cls e = cls e' → Crossing A side e → Crossing A side e')
    (retained : ∀ κ, θ * ((univ.filter fun e => cls e = κ).card : ℝ) ≤
      ((H.filter fun e => cls e = κ).card : ℝ))
    (side : X → Bool) :
    θ * ((univ.filter (Crossing A side)).card : ℝ) ≤ ((H.filter (Crossing A side)).card : ℝ) := by
  have fibers (S : Finset E) :
      (S.card : ℝ) = ∑ κ, ((S.filter fun e => cls e = κ).card : ℝ) := by
    have nat := card_eq_sum_card_fiberwise (s := S) (t := univ) (f := cls)
      (fun e _ => mem_univ (cls e))
    exact_mod_cast nat
  rw [fibers (univ.filter (Crossing A side)),fibers (H.filter (Crossing A side)),mul_sum]
  apply sum_le_sum
  intro κ _
  by_cases meets : ∃ e, cls e = κ ∧ Crossing A side e
  · obtain ⟨e₀,c₀,x₀⟩ := meets
    have all (e : E) (h : cls e = κ) : Crossing A side e := whole side e₀ e (c₀.trans h.symm) x₀
    have e1 : (univ.filter (Crossing A side)).filter (fun e => cls e = κ) =
        univ.filter fun e => cls e = κ := by
      ext e
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨fun h => h.2,fun h => ⟨all e h,h⟩⟩
    have e2 : (H.filter (Crossing A side)).filter (fun e => cls e = κ) =
        H.filter fun e => cls e = κ := by
      ext e
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,all e h.2⟩,h.2⟩⟩
    rw [e1,e2]
    exact retained κ
  · have empty : (univ.filter (Crossing A side)).filter (fun e => cls e = κ) = ∅ := by
      rw [filter_eq_empty_iff]
      intro e he h
      exact meets ⟨e,h,(mem_filter.mp he).2⟩
    rw [empty,card_empty,Nat.cast_zero,mul_zero]
    exact Nat.cast_nonneg _

/-- **Admissibility of the remainder and the transfer of tightness** (TeX
lines 2496–2520). `special p` says that the part of the port `p` comes from
`W` or from an auxiliary vertex, and `c` stands for `δΔ`.

"For a full edge cut `B` of size greater than `3δΔ/θ`, this retention gives
`σ(H) ≥ θ|B| - 2δΔ > 3δΔ - 2δΔ = δΔ > 0`. An edge cut of size at most
`3δΔ/θ` … Every edge of the cut therefore remains in `H`, and
`σ(H) = σ(Q)`. This proves admissibility of `H`. It also shows that, for
every edge cut `B` and forbidden part `Z`, zero slack in `H` implies zero
slack in `Q`." -/
theorem admissible_remainder [Fintype E] (A : System X P E) (H : Finset E) {θ c : ℝ}
    (hθ : 0 < θ) (hc : 0 < c) (special : Port X P → Prop) (admQ : Admissible A univ.val)
    (specialSlack : ∀ side p, special p →
      θ * (slack A univ.val side (portMark A p) : ℝ) ≤ (slack A H.val side (portMark A p) : ℝ))
    (otherSmall : ∀ p, ¬ special p →
      ((univ.filter fun e => portMark A p e = true).card : ℝ) ≤ c)
    (retention : ∀ side, θ * ((univ.filter (Crossing A side)).card : ℝ) ≤
      ((H.filter (Crossing A side)).card : ℝ))
    (smallCuts : ∀ side, ((univ.filter (Crossing A side)).card : ℝ) ≤ 3 * c / θ →
      ∀ e, Crossing A side e → e ∈ H) :
    Admissible A H.val ∧ ∀ side p, slack A H.val side (portMark A p) = 0 →
      slack A univ.val side (portMark A p) = 0 := by
  have key : ∀ side p, 0 ≤ slack A H.val side (portMark A p) ∧
      (slack A H.val side (portMark A p) = 0 → slack A univ.val side (portMark A p) = 0) := by
    intro side p
    have qNonneg := admQ side p
    by_cases sp : special p
    · have h := specialSlack side p sp
      have qReal : (0 : ℝ) ≤ (slack A univ.val side (portMark A p) : ℝ) := by
        exact_mod_cast qNonneg
      constructor
      · have real : (0 : ℝ) ≤ (slack A H.val side (portMark A p) : ℝ) :=
          le_trans (mul_nonneg hθ.le qReal) h
        exact_mod_cast real
      · intro zero
        have hz : (slack A H.val side (portMark A p) : ℝ) = 0 := by exact_mod_cast zero
        rw [hz] at h
        have le : (slack A univ.val side (portMark A p) : ℝ) ≤ 0 := by
          by_contra pos
          push Not at pos
          have prod := mul_pos hθ pos
          linarith
        have eq : (slack A univ.val side (portMark A p) : ℝ) = 0 := le_antisymm le qReal
        exact_mod_cast eq
    · have small := otherSmall p sp
      by_cases few : ((univ.filter (Crossing A side)).card : ℝ) ≤ 3 * c / θ
      · have all := smallCuts side few
        have same : slack A H.val side (portMark A p) =
            slack A univ.val side (portMark A p) := by
          rw [slack_eq_cut,slack_eq_cut]
          have e1 : H.filter (Crossing A side) = univ.filter (Crossing A side) := by
            ext e
            simp only [mem_filter,mem_univ,true_and]
            exact ⟨fun h => h.2,fun h => ⟨all e h,h⟩⟩
          have e2 : (H.filter fun e => Crossing A side e ∧ portMark A p e = true) =
              univ.filter fun e => Crossing A side e ∧ portMark A p e = true := by
            ext e
            simp only [mem_filter,mem_univ,true_and]
            exact ⟨fun h => h.2,fun h => ⟨all e h.1,h⟩⟩
          rw [e1,e2]
        rw [same]
        exact ⟨qNonneg,fun h => h⟩
      · push Not at few
        have ret := retention side
        have marked :
            ((H.filter fun e => Crossing A side e ∧ portMark A p e = true).card : ℝ) ≤ c := by
          have sub : (H.filter fun e => Crossing A side e ∧ portMark A p e = true) ⊆
              univ.filter fun e => portMark A p e = true :=
            fun e he => mem_filter.mpr ⟨mem_univ e,(mem_filter.mp he).2.2⟩
          have nat := card_le_card sub
          refine le_trans ?_ small
          exact_mod_cast nat
        have large : 3 * c < θ * ((univ.filter (Crossing A side)).card : ℝ) := by
          rw [div_lt_iff₀ hθ] at few
          linarith
        have pos : (0 : ℝ) < (slack A H.val side (portMark A p) : ℝ) := by
          rw [slack_eq_cut]
          push_cast
          linarith
        constructor
        · have real : (0 : ℝ) ≤ (slack A H.val side (portMark A p) : ℝ) := pos.le
          exact_mod_cast real
        · intro zero
          have hz : (slack A H.val side (portMark A p) : ℝ) = 0 := by exact_mod_cast zero
          rw [hz] at pos
          exact absurd pos (lt_irrefl 0)
  exact ⟨fun side p => (key side p).1,fun side p => (key side p).2⟩

end Forbidden

end Overfull.V64
