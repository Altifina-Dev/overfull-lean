import Overfull.V64CriticalQuotientSchedule
import Overfull.V64CriticalFactors

/-! Assign actual parallel copies to their occurrences in the quotient
cycle schedule, with every crossing copy covered. -/

namespace Overfull.V64.CriticalPetersen

open Finset PetersenWeights OutsideAttachments
open scoped Classical

variable {E : Type*} [Fintype E] {K : Multigraph PetersenVertex E}

set_option maxHeartbeats 6000000 in
private theorem selected_slots_degree : ∀ z l v,
    ((cycles z l).filter fun p => p ∈ vertexSlots v).card =
      if v = z ∨ (∃ i : Fin 3, l = shortCycle i ∧ v = neighbor z i) then 0 else 2 := by decide

theorem cover_quotient_copies (L : Layout K) (z : PetersenVertex) (blocks : Fin 3 → Bool) (c : Row → ℕ)
    (weights : ∀ p, surviving z p → L.weight p = 1+c (rows p).1+c (rows p).2)
    (away : ∀ e, surviving z (L.slot e)) :
    ∃ C : Index c → Finset E, (∀ e, ∃ t, e ∈ C t) ∧ ∀ t v, (K.onEdges (C t)).degree v =
      if v = z ∨ (∃ i : Fin 3, schedule z blocks c t = shortCycle i ∧ v = neighbor z i) then 0 else 2 := by
  let picks (t : Index c) := cycles z (schedule z blocks c t)
  let times (p : Slot) := univ.filter (fun t : Index c => p ∈ picks t)
  have pick (p : Slot) (valid : surviving z p) :
      ∃ f : times p → L.fiber p, Function.Surjective f := by
    have le : Fintype.card (L.fiber p) ≤ Fintype.card (times p) := by
      simp only [Fintype.card_coe]
      change L.weight p ≤ _
      rw [weights p valid]
      exact occurrences z blocks c p valid
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le le
    have pos : 0 < (L.fiber p).card := by change 0 < L.weight p; rw [weights p valid]; omega
    let _ : Nonempty (L.fiber p) := ⟨⟨(card_pos.mp pos).choose,(card_pos.mp pos).choose_spec⟩⟩
    exact ⟨Function.invFun emb,(Function.leftInverse_invFun emb.injective).surjective⟩
  choose select onto using pick
  let chosen (t : Index c) (p : picks t) : E := (select p.val (cycles_survive _ _ _ p.property)
    ⟨t,mem_filter.mpr ⟨mem_univ _,p.property⟩⟩).val
  have slot (t : Index c) (p : picks t) : L.slot (chosen t p) = p.val :=
    (mem_filter.mp (select p.val (cycles_survive _ _ _ p.property)
      ⟨t,mem_filter.mpr ⟨mem_univ _,p.property⟩⟩).property).2
  have inj (t : Index c) : Function.Injective (chosen t) :=
    fun p q eq => Subtype.ext ((slot t p).symm.trans ((congrArg L.slot eq).trans (slot t q)))
  let C (t : Index c) := univ.image (chosen t)
  refine ⟨C,?_,?_⟩
  · intro e
    have ef : e ∈ L.fiber (L.slot e) := mem_filter.mpr ⟨mem_univ _,rfl⟩
    obtain ⟨t,ht⟩ := onto (L.slot e) (away e) ⟨e,ef⟩
    have p : L.slot e ∈ picks t.val := (mem_filter.mp t.property).2
    exact ⟨t.val,mem_image.mpr ⟨⟨L.slot e,p⟩,mem_univ _,congrArg Subtype.val ht⟩⟩
  · intro t v
    have aux : ((C t).filter (K.Incident v)) =
        ((univ : Finset (picks t)).filter fun p => p.val ∈ vertexSlots v).image (chosen t) := by
      ext e
      constructor
      · intro he
        obtain ⟨p,_,rfl⟩ := mem_image.mp (mem_filter.mp he).1
        exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,(slot t p) ▸ ((L.incident_iff _ _).mp (mem_filter.mp he).2)⟩,rfl⟩
      · intro he
        obtain ⟨p,hp,rfl⟩ := mem_image.mp he
        exact mem_filter.mpr ⟨mem_image.mpr ⟨p,mem_univ _,rfl⟩,(L.incident_iff _ _).mpr
          ((slot t p) ▸ (mem_filter.mp hp).2)⟩
    rw [K.degree_onEdges,aux,card_image_of_injective _ (inj t)]
    have eq : (((univ : Finset (picks t)).filter fun p => p.val ∈ vertexSlots v).image Subtype.val) =
        (picks t).filter (fun p => p ∈ vertexSlots v) := by ext p; simp [and_comm]
    rw [← card_image_of_injective _ Subtype.val_injective,eq]
    exact selected_slots_degree ..

end Overfull.V64.CriticalPetersen
