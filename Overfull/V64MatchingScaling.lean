import Overfull.V64OddDensity
import Overfull.V64ScalingObstruction
import Overfull.V64MatchingPackingCover

/-! Theorem 12.3, the chromatic index of every positive replication. -/

namespace Overfull.V64
namespace Multigraph

open Finset
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] (G : Multigraph V E)

def MatchingScalingConclusion (d : ℕ) : Prop :=
  (∀ t : ℕ, 0 < t → (G.parallelCopies t).chromaticIndex =
    if d < G.oddDensity then ⌈(t:ℝ)*G.oddDensity⌉₊ else
    if Odd t ∧ d < G.chromaticIndex then t*d+1 else t*d) ∧
  (G.Feasible d → G.MatchingCover 2 (2*d) ∧
    (G.Regular d → G.PerfectMatchingCover 2 (2*d) ∧ ∀ t : ℕ, 0 < t →
      ((G.parallelCopies t).OneFactorization (t*d) ↔ Even t ∨ G.OneFactorization d)))

theorem matchingScaling_of_cover (goldberg : GoldbergSeymourTheorem) {d : ℕ}
    (maximum : G.maxDegree = d)
    (doubling : G.Feasible d → ¬ G.Colorable d → G.MatchingCover 2 (2*d))
    (classify : G.Feasible d → ¬ G.Colorable d → G.HasTightPetersenQuotient d) :
    G.MatchingScalingConclusion d := by
  have matched (f : G.Feasible d) : G.MatchingCover 2 (2*d) := by
    by_cases color : G.Colorable d
    · exact G.matchingCover_iff_parallelCopies_colorable.mpr (G.colorable_parallelCopies 2 color)
    · exact doubling f color
  have multi (f : G.Feasible d) (t : ℕ) :
      (G.parallelCopies t).Colorable (t*d) ↔ Even t ∨ G.Colorable d := by
    constructor
    · intro color
      by_cases good : G.Colorable d
      · exact Or.inr good
      · apply Or.inl
        by_contra notEven
        exact (classify f good).odd_replication G (Nat.not_even_iff_odd.mp notEven) color
    · rintro (even | color)
      · exact G.colorable_even_parallelCopies_of_double_cover even (matched f)
      · exact G.colorable_parallelCopies t color
  constructor
  · intro t tp
    have low := (G.parallelCopies t).maxDegree_le_chromaticIndex
    have hi := goldberg _ _ (G.parallelCopies t)
    have den := (G.parallelCopies t).ceil_oddDensity_le_chromaticIndex
    rw [G.maxDegree_parallelCopies,maximum] at low hi
    rw [G.oddDensity_parallelCopies] at hi den
    split_ifs with above obstruction
    · have strict : t*d < ⌈(t:ℝ)*G.oddDensity⌉₊ := by
        apply Nat.lt_ceil.mpr
        rw [Nat.cast_mul]
        exact mul_lt_mul_of_pos_left above (by exact_mod_cast tp)
      omega
    · have gamma : G.oddDensity ≤ d := le_of_not_gt above
      have ceil : ⌈(t:ℝ)*G.oddDensity⌉₊ ≤ t*d := Nat.ceil_le.mpr (by
        rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left gamma (Nat.cast_nonneg _))
      have f : G.Feasible d := ⟨fun v => (G.degree_le_maxDegree v).trans_eq maximum,G.oddDensity_le_iff.mp gamma⟩
      have notCol : ¬ G.Colorable d := fun h => obstruction.2.not_ge (G.chromaticIndex_le_of_colorable h)
      have higher : t*d < (G.parallelCopies t).chromaticIndex := lt_of_not_ge fun h =>
        (classify f notCol).odd_replication G obstruction.1 ((G.parallelCopies t).colorable_of_chromaticIndex_le h)
      omega
    · have gamma : G.oddDensity ≤ d := le_of_not_gt above
      have f : G.Feasible d := ⟨fun v => (G.degree_le_maxDegree v).trans_eq maximum,G.oddDensity_le_iff.mp gamma⟩
      have either : Even t ∨ G.Colorable d := by
        rcases Nat.even_or_odd t with he | ho
        · exact Or.inl he
        · exact Or.inr (G.colorable_of_chromaticIndex_le (le_of_not_gt (fun h => obstruction ⟨ho,h⟩)))
      exact le_antisymm ((G.parallelCopies t).chromaticIndex_le_of_colorable ((multi f t).mpr either)) low
  · intro f
    refine ⟨matched f,fun reg => ⟨G.perfectMatchingCover_of_regular_matchingCover reg (matched f),?_⟩⟩
    intro t _
    have regT : (G.parallelCopies t).Regular (t*d) := fun v => by rw [degree_parallelCopies,reg v]
    rw [← (G.parallelCopies t).colorable_iff_oneFactorization_of_regular regT,
      ← G.colorable_iff_oneFactorization_of_regular reg]
    exact multi f t

/-- The manuscript deduction through the matching decompositions of §11. -/
theorem matchingScaling_of_matchingPacking (goldberg : GoldbergSeymourTheorem) {d : ℕ}
    (maximum : G.maxDegree = d) (hd : 3 ≤ d)
    (packing : G.Feasible d → ¬ G.Colorable d → G.HasMatchingPacking d)
    (classify : G.Feasible d → ¬ G.Colorable d → G.HasTightPetersenQuotient d) :
    G.MatchingScalingConclusion d :=
  G.matchingScaling_of_cover goldberg maximum (fun f bad => (packing f bad).double_cover G hd) classify

end Multigraph

/-- **Theorem 12.3**. The second application of the structural theorem, to
the doubled graph, gives the double cover directly. -/
theorem matching_scaling (edmonds : EdmondsMatchingPolytopeTheorem) (ten : PlantholtTipnisTen)
    (goldberg : GoldbergSeymourTheorem) (c : ℝ) (cp : 0 < c) (c1 : c < 1) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E)
      (r : ℕ), 0 < r → n₀ ≤ G.order → 0 < G.maxDegree → G.MultiplicityLE r →
      G.ScalingRange c r G.maxDegree → G.MatchingScalingConclusion G.maxDegree := by
  obtain ⟨N,Np,classify⟩ := scaling_obstruction_of_edmonds edmonds ten c cp c1
  refine ⟨N,Np,?_⟩
  intro V E _ _ G r rp size dp cap range
  apply G.matchingScaling_of_cover goldberg rfl _ (fun f bad =>
    classify V E G r G.maxDegree rp dp size f cap bad range)
  intro f _
  apply G.matchingCover_iff_parallelCopies_colorable.mpr
  by_contra bad
  have cap₂ : (G.parallelCopies 2).MultiplicityLE (2*r) := fun u v => by
    rw [Multigraph.multiplicity_parallelCopies]
    exact Nat.mul_le_mul_left 2 (cap u v)
  exact G.double_has_no_tightPetersenQuotient G.maxDegree
    (classify _ _ _ (2*r) (2*G.maxDegree) (by omega) (by omega) size
      (G.feasible_parallelCopies 2 f) cap₂ bad (G.scalingRange_parallelCopies 2 range))

end Overfull.V64
