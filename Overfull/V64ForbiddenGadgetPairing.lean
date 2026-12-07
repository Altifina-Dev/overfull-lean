import Overfull.V64ForbiddenGadget
import Overfull.V64ForbiddenAttachmentPairing

/-! Pair the edges of an old heavy spoke and the two remaining incidences
with the star of the punctured multipartite gadget. -/

namespace Overfull.V64.ForbiddenExamples

open Finset Multigraph
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {G : Multigraph V E} {d p m : ℕ}

omit [Fintype V] in
theorem Gadget.pair {r : ℕ} (L : Gadget p m d r) (reg : G.Regular d) (large : 4 ≤ p)
    (c : V → Fin p) (pc : G.ProperVertex c) {x w : V} (ne : x ≠ w)
    (heavy : d-2 ≤ G.multiplicity x w) :
    ∃ σ : G.incidentEdges x ≃ L.T.graph.incidentEdges L.z,
      ∃ paint : ReplacementVertex x L.z → Fin p, (G.replaceVertex L.T.graph x L.z σ).ProperVertex paint := by
  let R := L.T.graph
  obtain ⟨col,proper,origin,rich⟩ := L.coloring (c w)
  let a (e : G.incidentEdges x) := c (G.otherEnd x e.val)
  let b (e : R.incidentEdges L.z) := col (R.otherAt L.z e).val
  have size : Fintype.card (G.incidentEdges x) = Fintype.card (R.incidentEdges L.z) :=
    (Fintype.card_coe _).trans ((reg x).trans ((L.regular L.z).symm.trans (Fintype.card_coe _).symm))
  have incid {e : E} (h : e ∈ G.parallelEdges x w) : G.Incident x e ∧ G.Incident w e := by
    rcases (mem_filter.mp h).2 with eq | eq <;> simp [Incident,eq]
  have sub : G.parallelEdges x w ⊆ G.incidentEdges x := fun _ h => G.mem_incidentEdges.mpr (incid h).1
  let S := univ.filter (fun e : G.incidentEdges x => a e ≠ c w)
  have exceptional : S.image Subtype.val ⊆ G.incidentEdges x \ G.parallelEdges x w := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    refine mem_sdiff.mpr ⟨f.property,fun hit => ?_⟩
    exact (mem_filter.mp hf).2 (congrArg c (G.otherEnd_eq (incid hit).1 (incid hit).2 ne.symm))
  have few := card_le_card exceptional
  rw [card_image_of_injective _ Subtype.val_injective,card_sdiff_of_subset sub] at few
  change S.card ≤ G.degree x-G.multiplicity x w at few
  rw [reg x] at few
  have avoids (e : R.incidentEdges L.z) : b e ≠ c w := by
    rw [← origin]
    apply proper.incident_ne R ((R.otherAt_eq_iff L.z e (R.otherAt L.z e)).mp rfl)
      (R.mem_incidentEdges.mp e.property)
    exact (R.otherAt L.z e).property
  obtain ⟨σ,compat⟩ := colored_pairing size large a b (c w) (show S.card ≤ 2 by omega) avoids rich
  exact ⟨σ,_,G.properVertex_replace R x L.z σ pc proper compat⟩

end Overfull.V64.ForbiddenExamples
