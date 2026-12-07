import Overfull.V69AlgorithmCertificate
import Overfull.V69AlgorithmResources
import Overfull.V69RegularAlgorithm

/-! The three algorithms of Theorem 13.1 on a named vertex list and binary
edge multiplicities. Separation is by the minimum-cut primitives used in
the manuscript. The bounds count those queries, enumerated tuples, and
digit tests in the bounded-order solver. -/

namespace Overfull.V69.Algorithm

open Finset Overfull.V64 Overfull.V64.Multigraph

def GeneralAlgorithm (c : ℝ) : Prop :=
  ∃ N k : ℕ, 7 ≤ N ∧ ∀ {n r : ℕ} {E : Type} [Fintype E] (G : Multigraph (Fin n) E)
    (μ : Sym2 (Fin n) → ℕ) (_weights : ∀ p, μ p = (G.bundle p).card),
    let D := G.maxDegree
    0 < D → 0 < r → G.MultiplicityLE r → (r:ℝ)*n ≤ (5-c)*D →
    (∀ (minimum : ℕ → Finset (Fin n)) (minCut : Finset (RootVertex n) → Finset (RootVertex n) → ℕ),
      (∀ d, D ≤ d → BinaryMinimumOddCut μ d (minimum d)) → RootMinimumCut μ D minCut →
      densityChromatic N μ r minimum minCut = G.chromaticIndex ∧
        (totalEdges μ).size ≤ inputLength μ r ∧ denseTests N μ D r minCut ≤ denseCoefficient N*(inputLength μ r)^8) ∧
    ∀ X : Fin 4 → Finset (Fin n), G.Feasible D → G.TightFamily D X →
      let W := outside X
      let F := numberedBlocks X W
      (∃ π : Fin n → Fin (4+W.card), ∀ i, vertexFiber π i = F i) ∧
      ∀ π : Fin n → Fin (4+W.card), (∀ i, vertexFiber π i = F i) →
        ((contractionColor μ D r k X).isSome ↔ (G.contract π).Colorable D) ∧
        ∀ L, contractionColor μ D r k X = some L →
          QuotientColor.Certificate (G.contract π) (blockTable μ F) D L ∧ L.length ≤ QuotientColor.outputBound (4+W.card) 4 k

def RegularAlgorithmAt (c : ℝ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ {n D r : ℕ} {E : Type} [Fintype E]
    (G : Multigraph (Fin n) E) (μ : Sym2 (Fin n) → ℕ) (_weights : ∀ p, μ p = (G.bundle p).card)
    (v : Fin n) (minCut : RegularAlgorithm.Shore n → RegularAlgorithm.Shore n → ℕ), LowCut.BinaryMinimumCut μ minCut →
    N ≤ n → 0 < D → 0 < r → G.Regular D → G.MultiplicityLE r → Even n → (r:ℝ)*n ≤ (6-c)*D →
    let raw := LowCut.enumerate minCut D v (List.finRange n)
    RegularAlgorithm.Correct G D (RegularAlgorithm.regularDecision μ D v minCut) ∧ raw.2 ≤ 64*n^3 ∧
      (RegularAlgorithm.tuples (RegularAlgorithm.shores raw.1)).card ≤ (64*n^2)^5 ∧
      ∀ X : RegularAlgorithm.Five n, (RegularAlgorithm.outside X).card=5 →
        (Fintype.piFinset (fun _ : PetersenVertex => RegularAlgorithm.cells X)).card ≤ 10^10

def ParameterAlgorithm : Prop :=
  ∃ N : ℕ, ∀ {n r : ℕ} {E : Type} [Fintype E] (G : Multigraph (Fin n) E)
    (μ : Sym2 (Fin n) → ℕ) (_weights : ∀ p, μ p = (G.bundle p).card),
    let D := G.maxDegree
    ∀ (hp : 0 < r), 0 < D → G.MultiplicityLE r →
      ∀ (minimum : ℕ → Finset (Fin n)) (minCut : Finset (RootVertex n) → Finset (RootVertex n) → ℕ),
      (∀ d, D ≤ d → BinaryMinimumOddCut μ d (minimum d)) → RootMinimumCut μ D minCut →
      (parameterDecision N μ D r minimum minCut = true ↔ G.Colorable D) ∧
        parameterTests N μ D r minCut ≤ parameterCoefficient N (n-4*evenOrder D r hp)*(inputLength μ r)^8

/-- Theorem 13.1. The input coefficient in part (3) is the explicit
computable function `parameterCoefficient N`. -/
theorem density_algorithms (edmonds : EdmondsMatchingPolytopeTheorem) (eight : PlantholtEight)
    (nine : PlantholtTipnisNine) (ten : PlantholtTipnisTen) (goldberg : GoldbergSeymourTheorem)
    {c : ℝ} (cp : 0 < c) (c1 : c < 1) : GeneralAlgorithm c ∧ RegularAlgorithmAt c ∧ ParameterAlgorithm := by
  obtain ⟨N,high,decision⟩ := densityDecision_correct edmonds eight nine ten cp c1
  obtain ⟨k,construct⟩ := contractionColor_correct cp
  refine ⟨⟨N,k,high,?_⟩,RegularAlgorithm.regular_algorithm edmonds ten cp c1,?_⟩
  · intro n r E _ G μ weights D pos hr cap dense
    refine ⟨?_,fun X feasible family => construct μ weights X family hr pos feasible cap dense⟩
    intro minimum minCut oddCut cut
    have d : 0 < (D:ℝ) := by exact_mod_cast pos
    have strict : r*n < 5*D := by
      have h : (r:ℝ)*n < 5*D := by nlinarith only [dense,mul_pos cp d]
      exact_mod_cast h
    exact ⟨densityChromatic_eq weights decision hr cap oddCut goldberg pos dense cut,
      (input_sizes μ r).2.2.1,dense_tests_bound weights rfl pos cap high cut strict⟩
  · obtain ⟨M,large,half⟩ := densityDecision_correct edmonds eight nine ten (c := 1/2) (by norm_num) (by norm_num)
    refine ⟨M,?_⟩
    intro n r E _ G μ weights D hr pos cap minimum minCut oddCut cut
    exact ⟨parameterDecision_iff weights half hr cap pos oddCut cut,
      parameter_tests_bound weights rfl pos cap large cut hr⟩

end Overfull.V69.Algorithm
