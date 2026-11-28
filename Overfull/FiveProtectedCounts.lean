import Overfull.FiveTypeCounts

/-! The at most thirty repair classes and one donor are the only
possible losses from the paired retained family. -/

namespace Overfull.BoundaryAugment

open Finset
open scoped Classical

variable {C : Type} [DecidableEq C]

theorem selection_counts (R keep M lost Q : Finset C) (a b : C) (ne : a≠b)
    (aM : a∈M) (bM : b∈M) (aR : a∉R) (bR : b∉R) (sub : keep⊆R)
    (m32 : M.card≤32) (few : lost.card≤1) (inc : M∪keep⊆Q) (extra : (Q \ (M∪keep)).card≤1) :
    keep.card≤Q.card ∧ (Q\R).card≤33 ∧ (keep∩(M∪lost)).card≤31 := by
  classical
  have outside : Q\R⊆M∪(Q \ (M∪keep)) := by
    intro x hx
    obtain ⟨inQ,outR⟩ := mem_sdiff.mp hx
    by_cases inM : x∈M
    · exact mem_union_left _ inM
    · exact mem_union_right _ (mem_sdiff.mpr ⟨inQ,fun h=>(mem_union.mp h).elim inM (fun h=>outR (sub h))⟩)
  have cap := (card_le_card outside).trans (card_union_le ..)
  let rest := (M.erase a).erase b
  have card : rest.card=M.card-1-1 := by
    rw [show rest=(M.erase a).erase b from rfl,card_erase_of_mem (mem_erase.mpr ⟨ne.symm,bM⟩),card_erase_of_mem aM]
  have loss : keep∩(M∪lost)⊆rest∪lost := by
    intro x hx
    obtain ⟨k,m⟩ := mem_inter.mp hx
    rcases mem_union.mp m with m|l
    · exact mem_union_left _ (mem_erase.mpr ⟨fun eq=>bR (eq ▸ sub k),
        mem_erase.mpr ⟨fun eq=>aR (eq ▸ sub k),m⟩⟩)
    · exact mem_union_right _ l
  have bound := (card_le_card loss).trans (card_union_le ..)
  exact ⟨card_le_card (subset_union_right.trans inc),by omega,by omega⟩

end Overfull.BoundaryAugment
