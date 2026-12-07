import Overfull.V64BoundaryRemainderAdmissible
import Overfull.V64BoundaryFiveLabels

/-! The tight-set alternative of Theorem 4.1 (TeX lines 2522–2574). If the
uncolored remainder `H` of the augmented quotient has no compatible circuit
decomposition, Lemma 4.3 gives five labels with half-degree forbidden parts.
The tightness conclusion of the first part carries them to `Q`, no label is
odd, no labels were merged, and the half-degree parts trace back to vertices
`v_i` of the even sets `T_i`. This is the second conclusion of the
theorem. -/

namespace Overfull.V64

open Finset ContractCircuit Forbidden
open scoped Classical

namespace BoundaryData

variable {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E} {k : ℕ}
  {part : V → Option (Fin k)} {a : ℝ} {D : ℕ} {S : BoundaryData G part a D}
  {paths : List (Σ x y : G.CombinedLabel part a D, (Crossings.recordGraph S.T₀).Walk x y)}
  {r : ℕ}

/-- If `H` has no compatible circuit decomposition, the second conclusion of
Theorem 4.1 holds. -/
theorem Valid.five_shore (h : S.Valid r) (hD : 0 < D) (reg : G.Regular D)
    (cuts : ∀ X : Finset V, Odd X.card → D ≤ (G.boundaryEdges X).card) (k5 : k ≤ 5)
    (distinct : ∀ P ∈ paths, P.1 ≠ P.2.1)
    (oddEnd : ∀ j, S.parity j = 1 → ∃! P, P ∈ paths ∧ (j = P.1 ∨ j = P.2.1))
    (ends : ∀ P ∈ paths, S.parity P.1 = 1 ∧ S.parity P.2.1 = 1)
    (noDec : ¬ HasDecomposition (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D)
      (S.remainder paths).val) :
    G.FiveShoreStructure D part := by
  obtain ⟨adm,tight⟩ := h.remainder_admissible hD distinct oddEnd ends
  obtain ⟨k5eq,T,w,unique,even,cores,mem,half⟩ := tight_alternative G hD reg part k5 S.N S.p
    h.perfect h.nonneg h.total h.prob
    ((G.detachedBoundary part a D).combinedLabel (G.detachedBoundaryLabel part a D) a D)
    (fun c => Quot.exists_rep c) S.assignV (fun v i hv => h.assignV_core hv)
    S.crossingGraph (G.boundaryRecipient part a D) S.final h.final_recipient S.edgeOf
    S.edgeOf_injective S.crossingGraph_joins S.crossingGraph_crossing h.allCrossing
    (pairOf paths) (auxInj distinct oddEnd ends) (auxOdd oddEnd ends) (S.remainder paths)
    (h.remainder_evenCuts reg distinct oddEnd ends) adm tight noDec
    (fiveLabelAlternative _ _ _)
  subst k5eq
  exact G.fiveShore_of_half_cuts reg cuts T w unique even cores mem half

end BoundaryData

end Overfull.V64
