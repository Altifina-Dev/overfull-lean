import LeanPool.Vizing.Main
import Overfull.Critical

/-! Vizing's upper bound supplies the degree-drop step in the critical
reduction at the beginning of §2.2. -/

namespace Overfull

/-- A finite simple graph of maximum degree strictly below the palette
size admits a proper edge colouring from that palette. -/
theorem colorable_of_degree_drop {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {k : ℕ} (hlt : H.maxDegree < k) : H.lineGraph.Colorable k :=
  (LeanPool.Vizing.lineGraph_colorable H).mono hlt

/-- To prove Theorem 1.1 it suffices to exclude sufficiently large critical
graphs at the stated threshold that satisfy every odd-set bound. -/
theorem generalCharacterization_of_critical_exclusion {m₀ : ℕ}
    (criticalCase : ∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
      m₀ ≤ Fintype.card W → 2 * ((Fintype.card W - 1) / 8) ≤ K.maxDegree →
      NoOddOverfull K K.maxDegree → K.lineGraph.chromaticNumber = (K.maxDegree : ℕ∞) + 1 →
      (∀ J : K.Subgraph, J < ⊤ → J.coe.lineGraph.Colorable K.maxDegree) → False) :
    GeneralCharacterization := by
  apply generalCharacterization_of_critical_case _ criticalCase
  intro _ _ H _ _ _ hlt
  exact colorable_of_degree_drop H hlt

end Overfull
