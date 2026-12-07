import Overfull.V64GeneralClass
import Overfull.V64AttachmentBounds
import Overfull.V64SharpPrescribedAttachments

/-! Corollary 11.3. The attachment inequality and equality for every
admissible number of outside vertices, with the same induced obstruction. -/

namespace Overfull.V64

open Finset SharpExpansion
open scoped Classical

private theorem sharp_attachment_minimal {T : FiniteGraph} {Y : Finset T.Vertex} {q D r t : ℕ}
    (sharp : AttachmentProperties T Y q D r t) (cls : T.graph.GeneralStructure D) :
    ∃ X : Fin 4 → Finset T.Vertex, T.graph.TightFamily D X ∧
      T.graph.DescribedObstruction D X (Yᶜ,T.graph.inducedEdges Yᶜ) ∧
      T.graph.MinimalObstruction D (Yᶜ,T.graph.inducedEdges Yᶜ) := by
  classical
  obtain ⟨X,family,inside,five⟩ := sharp.blocks
  let G := T.graph
  let U := Yᶜ
  let B := univ.biUnion X
  have bad : G.NoncolorableSubgraph D (U,G.inducedEdges U) := by
    refine ⟨subset_rfl,?_⟩
    rintro ⟨c,proper⟩
    apply sharp.noncolorable
    exact ⟨c,fun {v e f} he hf h => @proper v.val e f ((G.incident_inducedOn_iff v e).mp he)
      ((G.incident_inducedOn_iff v f).mp hf) h⟩
  obtain ⟨S,sub,minimal⟩ := exists_minimal_le_of_wellFoundedLT _ _ bad
  have desc := (cls.2 X family S).mp minimal
  have ub : B ⊆ U := by
    intro v hv
    obtain ⟨i,_,hit⟩ := mem_biUnion.mp hv
    exact (inside i).2 hit
  have hU := card_sdiff_add_card_eq_card ub
  have hS := card_sdiff_add_card_eq_card desc.2.2.1
  change (U \ B).card = 5 at five
  rw [five] at hU
  rw [desc.2.2.2.1] at hS
  have vertices : S.1 = U := eq_of_subset_of_card_le sub.1 (hU.symm.trans hS).le
  have same : S = (U,G.inducedEdges U) := Prod.ext vertices (desc.1.trans (congrArg G.inducedEdges vertices))
  exact ⟨X,family,same ▸ desc,same ▸ minimal⟩

theorem obstruction_attachments_of_edmonds (edmonds : EdmondsMatchingPolytopeTheorem)
    (eight : PlantholtEight) (nine : PlantholtTipnisNine) (ten : PlantholtTipnisTen)
    {c : ℝ} (cp : 0 < c) (c1 : c < 1) :
    ∃ N : ℕ, 0 < N ∧
      (∀ {D r : ℕ} (_hr : 0 < r) {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E},
        N ≤ Fintype.card V → G.Feasible D → G.MultiplicityLE r → (r:ℝ)*Fintype.card V ≤ (5-c)*D →
        ∀ {X : Fin 4 → Finset V}, G.TightFamily D X → ∀ {S}, G.DescribedObstruction D X S →
        ∀ {Y : Finset V}, Disjoint S.1 Y → Y.Nonempty → (G.edgesBetween S.1 Y).card ≤ min D (2*(r*Y.card)+2*r-1)) ∧
      (∀ {D r t : ℕ} (hr : 0 < r), 0 < t → 4*r ≤ D →
        let q := evenOrder D r hr
        N ≤ 4*q+1+t → (r:ℝ)*(4*q+1+t:ℕ) ≤ (5-c)*D →
        ∃ (T : FiniteGraph) (Y : Finset T.Vertex) (X : Fin 4 → Finset T.Vertex),
          T.graph.order = 4*q+1+t ∧ T.graph.Feasible D ∧ T.graph.maxDegree = D ∧ T.graph.MultiplicityLE r ∧
          T.graph.TightFamily D X ∧ T.graph.DescribedObstruction D X (Yᶜ,T.graph.inducedEdges Yᶜ) ∧
          T.graph.MinimalObstruction D (Yᶜ,T.graph.inducedEdges Yᶜ) ∧ Yᶜ.card = 4*q+1 ∧ Y.card = t ∧
          (T.graph.edgesBetween Yᶜ Y).card = min D (2*(r*t)+2*r-1)) := by
  classical
  obtain ⟨N,pos,general⟩ := general_structure_of_edmonds edmonds eight nine ten c cp c1
  obtain ⟨L,_,scale⟩ := general_class_scale cp 7
  refine ⟨max N L,pos.trans_le (le_max_left _ _),?_,?_⟩
  · intro D r hr V E _ _ G big feasible cap dense X family S described Y dis nonempty
    have ⟨large,_⟩ := scale hr ((le_max_right _ _).trans big) dense
    exact Multigraph.described_attachment_bound hr (by omega) feasible cap family described dis nonempty
  · intro D r t hr ht large q big dense
    obtain ⟨T,Y,sharp⟩ := attachment_with_blocks hr ht large
    have size : Fintype.card T.Vertex = 4*q+1+t := sharp.order_eq
    have bad : ¬ T.graph.Colorable D := fun col => by
      have := T.graph.chromaticIndex_le_of_colorable col
      rw [sharp.chromaticIndex] at this
      omega
    have cls := general hr (size ▸ (le_max_left _ _).trans big) (by omega) sharp.feasible sharp.cap bad (size ▸ dense)
    obtain ⟨X,family,desc,minimal⟩ := sharp_attachment_minimal sharp cls
    have boundary : T.graph.edgesBetween Yᶜ Y = T.graph.boundaryEdges Y := by
      ext e
      simp only [Multigraph.mem_edgesBetween,Multigraph.boundaryEdges,mem_filter,mem_univ,true_and,
        Multigraph.crosses_iff_ends,mem_compl]
      tauto
    refine ⟨T,Y,X,size,sharp.feasible,sharp.maximum,sharp.cap,family,desc,minimal,?_,sharp.tips,?_⟩
    · rw [card_compl,size,sharp.tips]
      omega
    · rw [boundary,sharp.boundary,Nat.mul_comm t r]

end Overfull.V64
