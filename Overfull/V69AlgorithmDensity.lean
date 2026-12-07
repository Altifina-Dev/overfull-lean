import Overfull.V69AlgorithmFour
import Overfull.V69AlgorithmRootList
import Overfull.V69AlgorithmOddCut

/-! The density decision and chromatic-index computation of Theorem 13.1(1).
The cut arguments are the binary minimum odd-cut and ordinary minimum-cut
primitives of the paper. -/

namespace Overfull.V69.Algorithm

open Finset Overfull.V64

variable {n : ℕ}

def feasibleDecision (N : ℕ) (μ : Sym2 (Fin n) → ℕ) (D r : ℕ)
    (minCut : Finset (RootVertex n) → Finset (RootVertex n) → ℕ) : Bool :=
  if n < N then (BoundedOrder.color μ D).isSome else largeDecision μ D r (tightList μ D minCut)

def degreeDecision (N : ℕ) (μ : Sym2 (Fin n) → ℕ) (D r : ℕ) (minimum : ℕ → Finset (Fin n))
    (minCut : Finset (RootVertex n) → Finset (RootVertex n) → ℕ) : Bool :=
  feasibleTest μ minimum D && feasibleDecision N μ D r minCut

def densityChromatic (N : ℕ) (μ : Sym2 (Fin n) → ℕ) (r : ℕ) (minimum : ℕ → Finset (Fin n))
    (minCut : Finset (RootVertex n) → Finset (RootVertex n) → ℕ) :=
  chromatic μ minimum fun _ => feasibleDecision N μ (maximumDegree μ) r minCut

def DensityDecisionCorrect (c : ℝ) (N : ℕ) : Prop :=
  ∀ {n D r : ℕ} {E : Type} [Fintype E] (G : Multigraph (Fin n) E)
    (μ : Sym2 (Fin n) → ℕ) (_weights : ∀ p, μ p = (G.bundle p).card)
    (minCut : Finset (RootVertex n) → Finset (RootVertex n) → ℕ),
    0 < r → 0 < D → G.Feasible D → G.MultiplicityLE r → (r:ℝ)*n ≤ (5-c)*D →
    RootMinimumCut μ D minCut → (feasibleDecision N μ D r minCut = true ↔ G.Colorable D)

theorem densityDecision_correct (edmonds : EdmondsMatchingPolytopeTheorem)
    (eight : PlantholtEight) (nine : PlantholtTipnisNine) (ten : PlantholtTipnisTen)
    {c : ℝ} (cp : 0 < c) (c1 : c < 1) : ∃ N : ℕ, 7 ≤ N ∧ DensityDecisionCorrect c N := by
  obtain ⟨A,_,structural⟩ := general_structure_of_edmonds edmonds eight nine ten c cp c1
  obtain ⟨B,_,scale⟩ := general_class_scale cp 71
  let N := max 7 (max A B)
  refine ⟨N,le_max_left ..,?_⟩
  intro n D r E _ G μ weights minCut hr pos feasible cap dense cut
  by_cases small : n < N
  · simpa only [feasibleDecision,small,ite_true] using BoundedOrder.color_isSome_iff μ G weights D
  · have large : max A B ≤ n := (le_max_right ..).trans (not_lt.mp small)
    have enough := (scale hr ((le_max_right ..).trans large) dense).1
    have cls (bad : ¬ G.Colorable D) : G.GeneralStructure D := structural hr
      (by simpa using (le_max_left A B).trans large) pos feasible cap bad (by simpa using dense)
    simp only [feasibleDecision,small,ite_false]
    exact largeDecision_iff weights feasible cap (by omega) cls _ (tightList_spec weights feasible.1 cut)

variable {E : Type} [Fintype E] {G : Multigraph (Fin n) E} {μ : Sym2 (Fin n) → ℕ}
    (weights : ∀ p, μ p = (G.bundle p).card) {D r N : ℕ} {c : ℝ} (correct : DensityDecisionCorrect c N)
    (hr : 0 < r) (cap : G.MultiplicityLE r) {minimum : ℕ → Finset (Fin n)}
    (oddCut : ∀ d, G.maxDegree ≤ d → BinaryMinimumOddCut μ d (minimum d))
    {minCut : Finset (RootVertex n) → Finset (RootVertex n) → ℕ}

include weights correct hr cap oddCut

theorem degreeDecision_iff (pos : 0 < D) (dense : (r:ℝ)*n ≤ (5-c)*D) (cut : RootMinimumCut μ D minCut) :
    degreeDecision N μ D r minimum minCut ↔ G.Colorable D := by
  simp only [degreeDecision,Bool.and_eq_true,feasibleTest_iff weights oddCut]
  constructor
  · rintro ⟨feasible,test⟩
    exact (correct G μ weights minCut hr pos feasible cap dense cut).mp test
  · intro col
    have upper := G.chromaticIndex_le_of_colorable col
    have fits := (feasible_degree_iff (G := G) D).mpr (max_le
      (G.maxDegree_le_chromaticIndex.trans upper) (G.ceil_oddDensity_le_chromaticIndex.trans upper))
    exact ⟨fits,(correct G μ weights minCut hr pos fits cap dense cut).mpr col⟩

theorem densityChromatic_eq (goldberg : GoldbergSeymourTheorem) (pos : 0 < G.maxDegree)
    (dense : (r:ℝ)*n ≤ (5-c)*G.maxDegree) (cut : RootMinimumCut μ G.maxDegree minCut) :
    densityChromatic N μ r minimum minCut = G.chromaticIndex := by
  unfold densityChromatic
  apply chromatic_eq weights oddCut goldberg
  intro feasible
  rw [maximumDegree_eq weights]
  exact correct G μ weights minCut hr pos feasible cap dense cut

end Overfull.V69.Algorithm
