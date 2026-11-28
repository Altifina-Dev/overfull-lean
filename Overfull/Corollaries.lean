import Overfull.BoundaryCuts
import Overfull.JustOverfull

/-! Only odd sets can be overfull when the color bound is at least the
maximum degree. This relates the two forms of the hypothesis in §1. -/

namespace Overfull

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem noOverfull_iff_noOddOverfull (d : ℕ) (hd : G.maxDegree ≤ d) :
    NoOverfull G d ↔ NoOddOverfull G d := by
  classical
  refine ⟨fun h S _ => h S, fun h S => ?_⟩
  by_cases odd : Odd S.card
  · exact h S odd
  · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp odd
    have size : (S.card : ℤ) = 2 * (↑(S.card / 2) : ℤ) := by omega
    have cut := completion_cut_identity G d hd S
    rw [graphEdgeEnds_cutSize] at cut
    have bound : (2 : ℤ) * inducedEdgeCount G S ≤ (d : ℤ) * S.card := by omega
    rw [size] at bound
    exact_mod_cast (show (inducedEdgeCount G S : ℤ) ≤ (d : ℤ) * (↑(S.card / 2) : ℤ) by
      linarith only [bound])

/-- Corollary 1.2 follows in the full range of Theorem 1.1 once its
sufficiency direction is established. -/
theorem regular_quarter_of_general (main : GeneralCharacterization) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (d : ℕ), G.IsRegularOfDegree d → 2 * ((n - 1) / 8) ≤ d →
      NoOddOverfull G d → OneFactorization G d := by
  obtain ⟨n₀, positive, characterize⟩ := main
  refine ⟨n₀, positive, ?_⟩
  intro n hn G _ d reg threshold odd
  have : NeZero n := ⟨by omega⟩
  have eqDegree := reg.maxDegree_eq
  rw [← eqDegree] at reg threshold odd ⊢
  apply (oneFactorization_iff_colorable_of_regular G reg).mpr
  apply (chromaticIndex_eq_maxDegree_iff G).mp
  exact (characterize n hn G threshold).mpr ((noOverfull_iff_noOddOverfull G _ le_rfl).mpr odd)

/-- Corollary 1.4 on the nonisolated support of a critical graph. -/
theorem just_overfull_of_general (main : GeneralCharacterization) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2 * ((n - 1) / 8) ≤ G.maxDegree → EdgeMinimal G G.maxDegree →
      (∀ v, ∃ w, G.Adj v w) →
      Odd n ∧ Nat.card G.edgeSet = G.maxDegree * (n / 2) + 1 := by
  classical
  obtain ⟨n₀, positive, characterize⟩ := main
  refine ⟨n₀, positive, ?_⟩
  intro n hn G _ threshold minimal neighbors
  have violates : ¬ NoOddOverfull G G.maxDegree := by
    intro bound
    apply minimal.1
    apply (chromaticIndex_eq_maxDegree_iff G).mp
    exact (characterize n hn G threshold).mpr ((noOverfull_iff_noOddOverfull G _ le_rfl).mpr bound)
  unfold NoOddOverfull at violates
  push Not at violates
  simpa only [Fintype.card_fin] using
    critical_just_overfull_of_odd_set G G.maxDegree minimal neighbors violates

end Overfull
