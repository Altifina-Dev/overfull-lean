import Overfull.V64EdgeDivision
import Overfull.V64MarkedWalkEstimate

/-! One marking simultaneously rounds all initial vertex degrees and
preserves the specified good and alternating walks in the correction graph. -/

namespace Overfull.V64.Marking

open Finset
open scoped Classical BigOperators

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]
noncomputable local instance (priority := 2000) : DecidableEq (Sym2 V) := Classical.decEq _

theorem choose_marks (H D : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel D.Adj]
    (q : Sym2 V → ℕ) {m : ℕ} (hm : 0 < m)
    (degH : ∀ v, H.degree v ≤ m) (degD : ∀ v, D.degree v ≤ m)
    (k : J → ℕ) (u v : J → V) (pattern : J → ℕ → Sym2 V → Finset Bool)
    {δ : ℝ} (δpos : 0 < δ) (η : J → ℝ) (ηpos : ∀ j, 0 < η j)
    (budget : Fintype.card V * (2*Real.exp (-2*δ^2/m)) +
      (∑ j, Real.exp (-2*(η j)^2*m/(k j+2:ℕ)^2)) < 1) :
    ∃ ω : Sym2 V → Bool,
      (∀ x, |initialDegree (H.incidenceFinset x) q ω - (∑ e ∈ H.incidenceFinset x, (q e:ℝ))/2| < δ)
      ∧ ∀ j, (𝔼 y, markedWalkCount D (k j+2) (u j) (v j) (pattern j) y) - η j*(m:ℝ)^(k j+1) <
        markedWalkCount D (k j+2) (u j) (v j) (pattern j) ω := by
  let d (x : V) := initialDegree (H.incidenceFinset x) q
  let df (x : V) (ω : Sym2 V → Bool) : ℝ :=
    if δ ≤ |d x ω - (𝔼 y, d x y)| then 1 else 0
  let f (j : J) := markedWalkCount D (k j+2) (u j) (v j) (pattern j)
  let wf (j : J) (ω : Sym2 V → Bool) : ℝ :=
    if f j ω ≤ (𝔼 y, f j y) - η j*(m:ℝ)^(k j+1) then 1 else 0
  have dbound (x : V) : (𝔼 ω, df x ω) ≤ 2*Real.exp (-2*δ^2/m) := by
    let c (e : Sym2 V) : ℝ := if e ∈ H.incidenceFinset x then 1 else 0
    have cap : ∑ e, c e^2 ≤ m := by
      simp only [c, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0), sum_boole]
      rw [show (univ.filter (fun e => e ∈ H.incidenceFinset x)) = H.incidenceFinset x by ext; simp,
        H.card_incidenceFinset_eq_degree]
      exact_mod_cast degH x
    apply two_sided_tail (d x) c _ δpos (by positivity) cap
    exact initialDegree_change _ _
  have wbound (j : J) : (𝔼 ω, wf j ω) ≤ Real.exp (-2*(η j)^2*m/(k j+2:ℕ)^2) := by
    exact marked_walk_lower_tail D (k j) m hm degD (u j) (v j) (pattern j) (ηpos j)
  let loss (ω : Sym2 V → Bool) := (∑ x, df x ω) + ∑ j, wf j ω
  have avg : (𝔼 ω, loss ω) < 1 := by
    unfold loss
    rw [expect_add_distrib, expect_sum_comm, expect_sum_comm]
    apply lt_of_le_of_lt _ budget
    apply add_le_add _ (sum_le_sum (fun j _ => wbound j))
    simpa using sum_le_sum (s := univ) (fun x _ => dbound x)
  obtain ⟨ω, _, hω⟩ := exists_lt_of_expect_lt univ_nonempty avg
  have dnn (x : V) : 0 ≤ df x ω := by unfold df; split_ifs <;> norm_num
  have wnn (j : J) : 0 ≤ wf j ω := by unfold wf; split_ifs <;> norm_num
  refine ⟨ω, fun x => ?_, fun j => ?_⟩
  · have one := (single_le_sum (s := univ) (fun x _ => dnn x) (mem_univ x)).trans
      (le_add_of_nonneg_right (sum_nonneg (s := univ) (fun j _ => wnn j)))
    have lt : df x ω < 1 := one.trans_lt hω
    unfold df at lt
    split_ifs at lt with bad
    · exact lt_irrefl _ lt |>.elim
    · simpa only [d, initialDegree_mean, not_le] using bad
  · have one := (single_le_sum (s := univ) (fun j _ => wnn j) (mem_univ j)).trans
      (le_add_of_nonneg_left (sum_nonneg (s := univ) (fun x _ => dnn x)))
    have lt : wf j ω < 1 := one.trans_lt hω
    unfold wf at lt
    split_ifs at lt with bad
    · exact lt_irrefl _ lt |>.elim
    · exact lt_of_not_ge bad

end Overfull.V64.Marking
