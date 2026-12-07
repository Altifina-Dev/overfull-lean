import Overfull.V64SharpAttachmentCut
import Overfull.V64SharpEraseTight

/-! The retained sharp cut has the prescribed size, and its old shore is
tight and admits no D-edge-coloring. -/

namespace Overfull.V64.SharpExpansion

open Finset Multigraph
open scoped Classical

noncomputable def FiniteGraph.detached (T : FiniteGraph) {I : Type} [Fintype I] (z : T.Vertex)
    (A : Finset T.Edge) (assign : A → I) : FiniteGraph :=
  { Vertex := DetachedVertex z I, Edge := A, graph := T.graph.detachVertex z A assign }

private theorem old_iff_not_tip {V I : Type*} [Fintype V] [Fintype I] (z : V) (x : DetachedVertex z I) :
    x ∉ detachedTips z I ↔ x ∈ detachedOld z I := by
  rw [detachedOld_eq_compl z I,mem_compl]

theorem FiniteGraph.detachedTips_complement (T : FiniteGraph) {I : Type} [Fintype I] (z : T.Vertex)
    (A : Finset T.Edge) (assign : A → I) :
    let U := T.detached z A assign
    let Y : Finset U.Vertex := detachedTips z I
    Yᶜ = detachedOld z I := by
  intro U Y
  ext a
  exact (show a ∈ Yᶜ ↔ a ∉ Y from Finset.mem_compl).trans (old_iff_not_tip z a)

theorem attachment_cut_data {D r t : ℕ} (hr : 0 < r) (ht : 0 < t) (large : 4*r ≤ D)
    (s : AttachmentStage (4*evenOrder D r hr+2) 0 D r t) :
    let z := s.mark 0
    ∃ (A : Finset s.T.Edge) (assign : A → Fin t),
      s.T.graph.inducedEdges (univ.erase z) ⊆ A ∧
      let T := s.T.detached z A assign
      let Y := detachedTips z (Fin t)
      T.graph.order = 4*evenOrder D r hr+1+t ∧ T.graph.Feasible D ∧ T.graph.maxDegree = D ∧
      T.graph.MultiplicityLE r ∧ T.graph.chromaticIndex = D+1 ∧ Y.card = t ∧
      T.graph.Tight D Yᶜ ∧ ¬ (T.graph.inducedOn Yᶜ).Colorable D ∧
      (T.graph.boundaryEdges Y).card = min D (2*(t*r)+2*r-1) := by
  intro z
  let q := evenOrder D r hr
  let R := s.T.graph
  have size : R.order = 4*q+2 := s.order_eq
  have enough := evenOrder_two_le D hr
  obtain ⟨A,assign,retain,cap,maximum,edges⟩ := capped_detachment s (by omega) hr ht large
  let H := R.detachVertex z A assign
  let Y := detachedTips z (Fin t)
  let O := detachedOld z (Fin t)
  have even : Even R.order := ⟨2*q+1,size.trans (by omega)⟩
  have noOld : ¬ (R.vertexDeletion z).Colorable D :=
    fun h => s.lower (R.colorable_of_vertexDeletion z s.reg even h)
  have no : ¬ H.Colorable D := fun h =>
    noOld (R.colorable_vertexDeletion_of_detachVertex z A assign retain h)
  have noInside : ¬ (H.inducedOn O).Colorable D := fun h =>
    noOld (R.colorable_vertexDeletion_of_detachedOld z A assign retain h)
  have chiUp := H.chromaticIndex_le_of_colorable (R.colorable_detachVertex z A assign s.upper)
  have chiDown : ¬ H.chromaticIndex ≤ D := fun h => no (H.colorable_of_chromaticIndex_le h)
  obtain ⟨M,perfect,twice⟩ := s.cover
  have cover := R.matchingCover_detachVertex z A assign (show R.MatchingCover 2 (2*D) from
    ⟨M,fun j => (perfect j).1,twice⟩)
  have feasible := H.feasible_of_matchingCover (t := 2) (by decide) cover
  have oldSize : O.card = ((univ : Finset s.T.Vertex).erase z).card := by simp [O]
  have tight : H.Tight D O := by
    obtain ⟨odd,count⟩ := R.tight_erase_of_even_regular z s.reg even
    exact ⟨oldSize ▸ odd, by
      rw [R.inducedEdgeCount_detachedOld z A assign retain,oldSize]
      exact count⟩
  have ord : H.order = 4*q+1+t := by
    rw [R.order_detachVertex,size,Fintype.card_fin]
    omega
  let T := s.T.detached z A assign
  let tips : Finset T.Vertex := detachedTips z (Fin t)
  have complement : tipsᶜ = O := s.T.detachedTips_complement z A assign
  refine ⟨A,assign,retain,ord,feasible,maximum,cap,(show H.chromaticIndex = D+1 by omega),
    (card_detachedTips z (Fin t)).trans (Fintype.card_fin _),?_,?_,edges⟩
  · change T.graph.Tight D tipsᶜ
    rw [complement]
    exact tight
  · change ¬ (T.graph.inducedOn tipsᶜ).Colorable D
    rw [complement]
    exact noInside

theorem attachment_cut_examples {D r t : ℕ} (hr : 0 < r) (ht : 0 < t) (large : 4*r ≤ D) :
    ∃ (T : FiniteGraph) (Y : Finset T.Vertex), T.graph.order = 4*evenOrder D r hr+1+t ∧
      T.graph.Feasible D ∧ T.graph.maxDegree = D ∧ T.graph.MultiplicityLE r ∧
      T.graph.chromaticIndex = D+1 ∧ Y.card = t ∧ T.graph.Tight D Yᶜ ∧
      ¬ (T.graph.inducedOn Yᶜ).Colorable D ∧ (T.graph.boundaryEdges Y).card = min D (2*(t*r)+2*r-1) := by
  obtain ⟨s⟩ := attachment_expansion hr ht large
  obtain ⟨A,assign,_,data⟩ := attachment_cut_data hr ht large s
  exact ⟨s.T.detached (s.mark 0) A assign,detachedTips (s.mark 0) (Fin t),data⟩

end Overfull.V64.SharpExpansion
