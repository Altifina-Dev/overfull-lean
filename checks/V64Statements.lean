import Overfull.V64Main

/-! The assumptions and conclusions of the two v64 deductions are written
out here independently of the named characterization predicates. -/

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
