import Overfull.V64PetersenMatchingRows

/-! The two pentagons remaining after a row is deleted each have diameter
two. The finite checks concern fifteen named slots and ten vertices. -/

namespace Overfull.V64.PetersenWeights

open Finset

def linkedSlots (j : Row) (u v : PetersenVertex) : Finset Slot := (vertexSlots u ∩ vertexSlots v) \ rowSlots j

theorem mem_linkedSlots {j : Row} {u v : PetersenVertex} {s : Slot} :
    s ∈ linkedSlots j u v ↔ (s ∈ vertexSlots u ∧ s ∈ vertexSlots v) ∧ s ∉ rowSlots j := by simp [linkedSlots]

theorem two_pentagon_sizes : ∀ j, (shore j).card = 5 ∧ (shore j)ᶜ.card = 5 := by decide

theorem linked_same_pentagon : ∀ j u v, (linkedSlots j u v).Nonempty → (u ∈ shore j ↔ v ∈ shore j) := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem pentagon_diameter_two : ∀ j u v, (u ∈ shore j ↔ v ∈ shore j) →
    ∃ t, (linkedSlots j u t).Nonempty ∧ (linkedSlots j t v).Nonempty := by decide +kernel

theorem slot_on_pentagon (j : Row) (w : PetersenVertex) : ∃ s ∈ vertexSlots w, s ∉ rowSlots j := by
  obtain ⟨_,⟨s,hs⟩,_⟩ := pentagon_diameter_two j w w Iff.rfl
  exact ⟨s,(mem_linkedSlots.mp hs).1.1,(mem_linkedSlots.mp hs).2⟩

end Overfull.V64.PetersenWeights
