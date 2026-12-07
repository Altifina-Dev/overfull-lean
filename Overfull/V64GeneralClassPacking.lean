import Overfull.V64PetersenMatchingRows
import Overfull.V64PetersenMatchingPartition
import Overfull.V64ContractionMatchings

/-! The matching classes in Corollary 11.5. The residual copies carry
their original Petersen slot, hence lie in exactly two of the six rows. -/

namespace Overfull.V64

open Finset PetersenWeights
open scoped Classical

structure MatchingPackingData {V E : Type*} (G : Multigraph V E) (D : ℕ) where
  count : Row → ℕ
  degree_eq : D = 3 + ∑ j, count j
  label : E → Option (Row × ℕ)
  slot : E → Slot
  range : ∀ e j k, label e = some (j,k) → k < count j
  extra : ∀ j k, k < count j → ∀ v, ∃! e, G.Incident v e ∧ label e = some (j,k)
  base : ∀ j v, ∃! e, G.Incident v e ∧ label e = none ∧ slot e ∈ rowSlots j

theorem PetersenObstruction.matchingPacking_with_slots {E : Type*} [Fintype E] {R : Multigraph PetersenVertex E}
    {D : ℕ} (obs : PetersenObstruction R D) : ∃ p : MatchingPackingData R D,
      (∀ e, Presents (p.slot e) (R.ends e).1 (R.ends e).2) ∧
      ∀ s, ∃! e, p.slot e = s ∧ p.label e = none := by
  obtain ⟨c,label,total,range,base,extra⟩ := partition_of_nonfactorizable obs.2.2.1 obs.2.1 obs.1.2
    (fun h => obs.not_colorable ⟨h.choose,h.choose_spec.1⟩)
  let l := layoutOfSupport obs.2.2.1
  refine ⟨⟨c,total,label,l.slot,range,extra,?_⟩,l.presents,?_⟩
  · intro j v
    obtain ⟨s,⟨sj,sv⟩,uniqSlot⟩ := unique_slot_at_row j v
    obtain ⟨e,⟨pair,he⟩,uniqEdge⟩ := base s
    have pos := (l.slot_iff e s).mpr pair
    refine ⟨e,⟨(l.incident_iff e v).mpr (pos ▸ sv),he,pos ▸ sj⟩,?_⟩
    rintro f ⟨inc,zero,atRow⟩
    have place := uniqSlot (l.slot f) ⟨atRow,(l.incident_iff f v).mp inc⟩
    exact uniqEdge f ⟨(l.slot_iff f s).mp place,zero⟩
  · intro s
    simpa only [l.slot_iff] using base s

theorem PetersenObstruction.matchingPacking {E : Type*} [Fintype E] {R : Multigraph PetersenVertex E}
    {D : ℕ} (obs : PetersenObstruction R D) : Nonempty (MatchingPackingData R D) :=
  ⟨obs.matchingPacking_with_slots.choose⟩

namespace Multigraph

variable {V E W : Type*} [Fintype E] {G : Overfull.V64.Multigraph V E} {π : V → W}

theorem MatchingLift.lift_unique (m : G.MatchingLift π) (P : G.SurvivingEdge π → Prop) (v : V)
    (unique : ∃! e, (G.contract π).Incident (π v) e ∧ P e) : ∃! e, G.Incident v e ∧ P (m.parent e) := by
  obtain ⟨e,⟨incident,good⟩,uniq⟩ := unique
  let t : (G.contract π).incidentEdges (π v) := ⟨e,(G.contract π).mem_incidentEdges.mpr incident⟩
  let f := (m.star v).symm t
  have val : m.parent f.val = e :=
    (m.star_parent v f).symm.trans (congrArg Subtype.val ((m.star v).apply_symm_apply t))
  refine ⟨f.val,⟨G.mem_incidentEdges.mp f.property,val ▸ good⟩,?_⟩
  rintro g ⟨hit,pg⟩
  let s : G.incidentEdges v := ⟨g,G.mem_incidentEdges.mpr hit⟩
  have pair : ((m.star v) s).val = e := by
    apply uniq
    refine ⟨(G.contract π).mem_incidentEdges.mp ((m.star v) s).property,?_⟩
    exact (m.star_parent v s) ▸ pg
  have eq : (m.star v) s = t := Subtype.ext pair
  exact congrArg Subtype.val ((m.star v).injective (eq.trans ((m.star v).apply_symm_apply t).symm))

def MatchingLift.pullPacking (m : G.MatchingLift π) {D : ℕ} (p : MatchingPackingData (G.contract π) D) :
    MatchingPackingData G D := by
  refine ⟨p.count,p.degree_eq,p.label ∘ m.parent,p.slot ∘ m.parent,fun e => p.range (m.parent e),?_,?_⟩
  · intro j k hk v
    exact m.lift_unique (fun e => p.label e = some (j,k)) v (p.extra j k hk (π v))
  · intro j v
    exact m.lift_unique (fun e => p.label e = none ∧ p.slot e ∈ rowSlots j) v (p.base j (π v))

theorem MatchingLift.liftPacking (m : G.MatchingLift π) {D : ℕ} (p : MatchingPackingData (G.contract π) D) :
    Nonempty (MatchingPackingData G D) := ⟨m.pullPacking p⟩

end Multigraph
end Overfull.V64
