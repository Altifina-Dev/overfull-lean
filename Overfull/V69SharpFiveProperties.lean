import Overfull.V69SharpFourContraction
import Overfull.V69SharpDeletionConnected

/-! The simple graph of order 5q−1 and its four-clique contractions are
all noncolorable. Every properly contained nontrivial tight shore in
the simple graph is one of its five cliques. -/

namespace Overfull.V69.Sharp

open Finset Overfull.V64 Overfull.V64.Multigraph
open scoped Classical

variable {D : ℕ} (s : FiveStage D)

theorem punctured_simple : (punctured s).MultiplicityLE 1 :=
  s.T.graph.cap_inducedOn (stage_simple s) _

theorem punctured_feasible : (punctured s).Feasible D := s.T.graph.feasible_inducedOn s.feasible _

theorem punctured_connected (odd : Odd D) : (punctured s).Connected :=
  deletion_connected s.T.graph s.reg s.feasible (stage_connected s) (five_even s odd) _

theorem punctured_bad (odd : Odd D) : ¬ (punctured s).Colorable D :=
  fun c => s.lower (s.T.graph.colorable_of_vertexDeletion _ s.reg (five_even s odd) c)

theorem punctured_degree_index (odd : Odd D) :
    (punctured s).maxDegree = D ∧ (punctured s).chromaticIndex = D+1 := by
  let G := punctured s
  change G.maxDegree = D ∧ G.chromaticIndex = D+1
  have cap := punctured_feasible s
  have bound : G.maxDegree ≤ D := Finset.sup_le fun v _ => cap.1 v
  have upper := G.chromaticIndex_le_of_colorable (simple_vizing G (punctured_simple s) G.degree_le_maxDegree)
  have lower : ¬ G.chromaticIndex ≤ D := fun h => punctured_bad s odd (G.colorable_of_chromaticIndex_le h)
  omega

theorem simpleSmall {V E : Type} [Fintype V] [Fintype E] (G : Multigraph V E)
    (simple : G.MultiplicityLE 1) (bound : Fintype.card V ≤ D) : G.Colorable D := by
  by_cases zero : D=0
  · have empty : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
    have : IsEmpty E := Function.isEmpty fun e => (G.ends e).1
    exact ⟨isEmptyElim,by intro v; exact isEmptyElim v⟩
  · have color := simple_vizing G simple (d := D-1) (by
      intro v
      have deg := G.bundleSupport.degree_lt_card_verts v
      rw [← Marking.simple_degree_eq G simple v] at deg
      omega)
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ D)] using color

theorem partial_feasible (i : Fin 5) : (partialGraph s i).Feasible D := by
  convert! (punctured s).feasible_contract (collapse s i) (punctured_feasible s) (collapse_tight s i) using 1

theorem partial_bad (large : 5 ≤ D) (odd : Odd D) (i : Fin 5) : ¬ (partialGraph s i).Colorable D := by
  rintro ⟨c,hc⟩
  let G := punctured s
  have size (w : PartialVertex s i) : (vertexFiber (collapse s i) w).card ≤ D := by
    rcases w with v|⟨⟨b,j⟩,hz,hj⟩
    · rw [collapse_fiber_left,card_singleton]; omega
    · rw [collapse_fiber_right]
      cases b
      · exact (outer_full s j).1.le
      · obtain ⟨v,hv⟩ := live_single s (by simp [fivePositions]) hz
        rw [hv,card_singleton]; omega
  have interiors (w : PartialVertex s i) : (G.inducedOn (vertexFiber (collapse s i) w)).Colorable D :=
    simpleSmall _ (G.cap_inducedOn (punctured_simple s) _) ((Fintype.card_coe _).trans_le (size w))
  obtain ⟨C,proper,_⟩ := G.extends_contractColoring _ (punctured_feasible s) (collapse_tight s i) interiors hc
  exact punctured_bad s odd ⟨C,proper⟩

end Overfull.V69.Sharp
