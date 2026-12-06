import Overfull.V64Main
import Overfull.V64SharpMain
import Overfull.V64SharpEndpointTheorem

/-! Independent statement checks for the two v64 deductions and for both
unconditional sharpness constructions at the strict integer thresholds. -/

open Overfull.V64

example (structureThm : StructureTheorem) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ (r n m : ℕ), 0 < r → n₀ ≤ n →
      ∀ G : Multigraph (Fin n) (Fin m), G.MultiplicityLE r →
        G.maxDegree > r * (2 * ((n - 1) / 8) - 1) →
        (G.chromaticIndex = G.maxDegree ↔
          ∀ X : Finset (Fin n), Odd X.card →
            2 * G.inducedEdgeCount X ≤ G.maxDegree * (X.card - 1)) :=
  general_of_structure structureThm

example (structureThm : StructureTheorem) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ (r n m D : ℕ), 0 < r → n₀ ≤ n →
      ∀ G : Multigraph (Fin n) (Fin m), G.MultiplicityLE r → (∀ v, G.degree v = D) →
        D > r * (2 * (n / 10) - 1) →
        ((∃ color : Fin m → Fin D, G.Proper color ∧
          ∀ v i, ∃ e, G.Incident v e ∧ color e = i) ↔
          ∀ X : Finset (Fin n), Odd X.card →
            2 * G.inducedEdgeCount X ≤ D * (X.card - 1)) :=
  regular_of_structure structureThm

example : ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ r : ℕ, 0 < r →
    (∀ n : ℕ, n₀ ≤ n → let Δ := r * (2 * ((n - 1) / 8) - 1)
      ∃ T : SharpExpansion.FiniteGraph, Fintype.card T.Vertex = n ∧ T.graph.Connected ∧
        T.graph.maxDegree = Δ ∧ (∀ u v, T.graph.multiplicity u v ≤ r) ∧
        (∀ X : Finset T.Vertex, Odd X.card → 2 * T.graph.inducedEdgeCount X ≤ Δ * (X.card - 1)) ∧
        T.graph.chromaticIndex = Δ + 1) ∧
    (∀ n : ℕ, n₀ ≤ n → Even n → let Δ := r * (2 * (n / 10) - 1)
      ∃ T : SharpExpansion.FiniteGraph, Fintype.card T.Vertex = n ∧ T.graph.Connected ∧
        (∀ v, T.graph.degree v = Δ) ∧ (∀ u v, T.graph.multiplicity u v ≤ r) ∧
        (∀ X : Finset T.Vertex, Odd X.card → 2 * T.graph.inducedEdgeCount X ≤ Δ * (X.card - 1)) ∧
        T.graph.chromaticIndex = Δ + 1) := SharpExpansion.main_sharpness

example (Δ r : ℕ) (hr : 0 < r) (hΔ : 0 < Δ) (large : 4*r ≤ Δ) :
    let q := evenOrder Δ r hr
    ∃ (m : ℕ) (G : Multigraph (Fin (4*q+2)) (Fin m)),
      G.Feasible Δ ∧ (∀ u v, G.multiplicity u v ≤ r) ∧ Δ < G.chromaticIndex ∧
      ∀ X : Fin 4 → Finset (Fin (4*q+2)), G.TightFamily Δ X →
      ∀ S, G.DescribedObstruction Δ X S → ∀ u ∉ S.1, G.degree u = 4*r-1 :=
  endpointSharpness_four Δ r hr hΔ large
