import Overfull.V69CoverCharge
import Overfull.V64GeneralClassCompression
import Overfull.V64GeneralClassSubgraph

/-! Every noncolorable graph with a vertex cover of size s has a
noncolorable induced witness on at most 3s−1 vertices (Lemma 13.4). -/

namespace Overfull.V69.Cover

open Finset Overfull.V64 Overfull.V64.Multigraph
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E)

theorem bounded_cover_witness {D : ℕ} (S : Finset V) (cover : VertexCover G S)
    (bound : ∀ v, G.degree v ≤ D) (bad : ¬G.Colorable D) :
    ∃ U : Finset V, U.card ≤ 3*S.card-1 ∧ ¬(G.inducedOn U).Colorable D := by
  obtain ⟨⟨U,F⟩,minimal⟩ := G.exists_minimalObstruction bad
  have original := minimal.prop
  let J := G.supportedGraph U F original.1
  have notColor : ¬J.Colorable D := fun h =>
    original.2 ((G.colorable_supportedGraph_iff U F original.1 D).mp h)
  have size {P : Finset U × Finset F} (subgraph : J.NoncolorableSubgraph D P) :
      U.card = P.1.card ∧ F.card = P.2.card := by
    have old := G.lift_noncolorable_supportedGraph U F original.1 subgraph
    have eq := minimal.eq_of_ge old ⟨originalVertices_subset ..,originalVertices_subset ..⟩
    exact ⟨(congrArg (fun T : Finset V × Finset E => T.1.card) eq).trans (originalVertices_card ..),
      (congrArg (fun T : Finset V × Finset E => T.2.card) eq).trans (originalVertices_card ..)⟩
  have del (e : F) : (J.onEdges (univ.erase e)).Colorable D := by
    by_contra fail
    have h := (size (P := (univ,univ.erase e))
      ⟨fun _ _ => J.mem_inducedEdges.mpr ⟨mem_univ _,mem_univ _⟩,fail⟩).2
    have pos := card_pos.mpr ⟨e.val,e.property⟩
    simp [card_erase_of_mem] at h
    omega
  have positive (v : U) : 0 < J.degree v := by
    by_contra! h
    have no (e : F) : ¬J.Incident v e := fun meets => by
      have positive : 0 < J.degree v := card_pos.mpr ⟨e,J.mem_incidentEdges.mpr meets⟩
      omega
    have support : univ ⊆ J.inducedEdges (univ.erase v) := by
      intro e _
      apply J.mem_inducedEdges.mpr
      exact ⟨mem_erase.mpr ⟨fun eq => no e (Or.inl eq.symm),mem_univ _⟩,
        mem_erase.mpr ⟨fun eq => no e (Or.inr eq.symm),mem_univ _⟩⟩
    have lift : ¬(J.onEdges univ).Colorable D := by
      rintro ⟨c,ok⟩
      exact notColor ⟨fun e => c ⟨e,mem_univ _⟩,fun {y i j} hi hj eq =>
        congrArg Subtype.val (@ok y ⟨i,mem_univ _⟩ ⟨j,mem_univ _⟩ hi hj eq)⟩
    have hcard := (size (P := (univ.erase v,univ)) ⟨support,lift⟩).1
    have pos := card_pos.mpr ⟨v.val,v.property⟩
    simp [card_erase_of_mem] at hcard
    omega
  let S' := univ.filter (fun v : U => v.val ∈ S)
  have covers : VertexCover J S' := by
    intro e
    simpa [S',J,supportedGraph] using cover e.val
  have limit (v : U) : J.degree v ≤ D := by
    apply le_trans _ (bound v.val)
    apply card_le_card_of_injOn (fun e : F => e.val)
    · intro e he
      exact G.mem_incidentEdges.mpr ((G.incident_supportedGraph U F original.1 v e).mp
        (J.mem_incidentEdges.mp he))
    · exact Subtype.val_injective.injOn
  have sBound : S'.card ≤ S.card := card_le_card_of_injOn Subtype.val
    (fun _ hw => (mem_filter.mp hw).2) Subtype.val_injective.injOn
  have result := critical_order_bound J S' covers limit notColor (fun e => by
    apply J.colorable_onEdges_mono _ (del e)
    intro k hk
    simpa using hk) positive
  simp only [Fintype.card_coe] at result
  exact ⟨U,by omega,original.inducedOn (Subset.rfl)⟩

end Overfull.V69.Cover
