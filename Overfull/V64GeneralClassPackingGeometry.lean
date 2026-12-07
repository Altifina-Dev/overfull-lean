import Overfull.V64GeneralClassPackingTheorem

/-! The surviving copy at each Petersen slot and its lifts at every vertex.
Local incidence is preserved by the same star bijections for all slots. -/

namespace Overfull.V64

open Finset PetersenWeights
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {G : Multigraph V E} {D : ℕ}

omit [Fintype V] in
theorem Multigraph.MatchingLift.parent_incident {W : Type*} {π : V → W} (transfer : G.MatchingLift π)
    {v : V} {e : E} (h : G.Incident v e) : (G.contract π).Incident (π v) (transfer.parent e) := by
  let k : G.incidentEdges v := ⟨e,G.mem_incidentEdges.mpr h⟩
  let t : (G.contract π).incidentEdges (π v) := transfer.star v k
  have atV : (G.contract π).Incident (π v) t.val := (G.contract π).mem_incidentEdges.mp t.property
  exact (transfer.star_parent v k) ▸ atV

namespace PetersenPacking

variable (p : PetersenPacking G D)

abbrev lifted := p.transfer.pullPacking p.quotient

noncomputable def edge (s : Slot) : G.SurvivingEdge p.project := (p.simple s).choose

theorem slot_edge (s : Slot) : p.quotient.slot (p.edge s) = s := (p.simple s).choose_spec.1.1
theorem label_edge (s : Slot) : p.quotient.label (p.edge s) = none := (p.simple s).choose_spec.1.2

theorem eq_edge {e : G.SurvivingEdge p.project} {s : Slot} (hs : p.quotient.slot e = s)
    (base : p.quotient.label e = none) : e = p.edge s := (p.simple s).choose_spec.2 e ⟨hs,base⟩

theorem edge_injective : Function.Injective (fun s => (p.edge s).val) := by
  intro s t same
  have eq : p.edge s = p.edge t := Subtype.ext same
  exact (p.slot_edge s).symm.trans ((congrArg p.quotient.slot eq).trans (p.slot_edge t))

theorem parent_incident {v : V} {e : E} (h : G.Incident v e) :
    (G.contract p.project).Incident (p.project v) (p.transfer.parent e) := p.transfer.parent_incident h

theorem parent_injective_at {v : V} {e f : E} (he : G.Incident v e) (hf : G.Incident v f)
    (same : p.transfer.parent e = p.transfer.parent f) : e = f := by
  let a : G.incidentEdges v := ⟨e,G.mem_incidentEdges.mpr he⟩
  let b : G.incidentEdges v := ⟨f,G.mem_incidentEdges.mpr hf⟩
  have read : (p.transfer.star v a).val = (p.transfer.star v b).val := by
    rw [p.transfer.star_parent,p.transfer.star_parent]
    exact same
  exact congrArg Subtype.val ((p.transfer.star v).injective (Subtype.ext read))

theorem slot_at_vertex {v : V} {e : E} (inc : G.Incident v e) : p.lifted.slot e ∈ vertexSlots (p.project v) := by
  change p.quotient.slot (p.transfer.parent e) ∈ _
  rw [p.slots]
  exact (p.layout.incident_iff _ _).mp (p.parent_incident inc)

theorem lifted_edge_slot (s : Slot) : p.lifted.slot (p.edge s).val = s := by
  change p.quotient.slot (p.transfer.parent _) = _
  rw [p.transfer.surviving,p.slot_edge]

theorem lifted_edge_label (s : Slot) : p.lifted.label (p.edge s).val = none := by
  change p.quotient.label (p.transfer.parent _) = _
  rw [p.transfer.surviving,p.label_edge]

theorem lifted_surviving {e : E} (ext : p.project (G.ends e).1 ≠ p.project (G.ends e).2)
    (base : p.lifted.label e = none) : e = (p.edge (p.lifted.slot e)).val := by
  let k : G.SurvivingEdge p.project := ⟨e,ext⟩
  have par : p.transfer.parent e = k := p.transfer.surviving k
  apply congrArg Subtype.val (a₁ := k)
  apply p.eq_edge
  · exact congrArg p.quotient.slot par.symm
  · exact par ▸ base

theorem slot_star (v : V) {s : Slot} (hit : s ∈ vertexSlots (p.project v)) :
    ∃! e, G.Incident v e ∧ p.lifted.slot e = s ∧ p.lifted.label e = none := by
  apply p.transfer.lift_unique (fun e => p.quotient.slot e = s ∧ p.quotient.label e = none)
  refine ⟨p.edge s,⟨?_,p.slot_edge s,p.label_edge s⟩,fun e h => p.eq_edge h.2.1 h.2.2⟩
  apply (p.layout.incident_iff _ _).mpr
  rw [← p.slots,p.slot_edge]
  exact hit

end PetersenPacking
end Overfull.V64
