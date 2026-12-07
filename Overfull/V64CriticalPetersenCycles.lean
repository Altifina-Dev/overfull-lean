import Overfull.V64SimplePetersenNeighbors

/-! The three eight-cycles and the two spanning cycles of the Petersen
graph with one vertex removed, as used in Corollary 12.1(2).
Slots 0–4 are the outer pentagon, 5–9 the inner pentagon, and 10–14 the spokes. -/

namespace Overfull.V64.CriticalPetersen

open Finset PetersenWeights OutsideAttachments

/-- The first three cycles omit the corresponding neighbor of z. -/
def cycles (z : PetersenVertex) : Fin 5 → Finset Slot :=
  if z.1 then ![![{0,1,2,4,6,9,13,14},{0,2,3,4,7,9,11,12},{1,3,6,7,11,12,13,14},{0,1,3,4,6,7,9,12,13},{0,2,4,6,7,11,12,13,14}],![{0,1,2,3,5,7,10,14},{0,1,3,4,5,8,12,13},{2,4,7,8,10,12,13,14},{0,1,2,4,5,7,8,13,14},{0,1,3,7,8,10,12,13,14}],![{0,1,2,4,6,9,13,14},{1,2,3,4,6,8,10,11},{0,3,8,9,10,11,13,14},{0,1,2,3,6,8,9,10,14},{1,2,4,8,9,10,11,13,14}],![{0,1,2,3,5,7,10,14},{0,2,3,4,7,9,11,12},{1,4,5,9,10,11,12,14},{1,2,3,4,5,7,9,10,11},{0,2,3,5,9,10,11,12,14}],![{1,2,3,4,6,8,10,11},{0,1,3,4,5,8,12,13},{0,2,5,6,10,11,12,13},{0,2,3,4,5,6,8,11,12},{1,3,4,5,6,10,11,12,13}]] z.2
  else ![![{2,3,5,6,8,9,12,14},{1,2,5,7,8,9,11,13},{1,3,6,7,11,12,13,14},{1,2,3,5,6,7,8,11,14},{1,3,5,8,9,11,12,13,14}],![{2,3,5,6,8,9,12,14},{3,4,5,6,7,9,10,13},{2,4,7,8,10,12,13,14},{2,3,4,6,7,8,9,10,12},{2,4,5,6,9,10,12,13,14}],![{3,4,5,6,7,9,10,13},{0,4,5,6,7,8,11,14},{0,3,8,9,10,11,13,14},{0,3,4,5,7,8,9,11,13},{0,3,5,6,7,10,11,13,14}],![{0,4,5,6,7,8,11,14},{0,1,6,7,8,9,10,12},{1,4,5,9,10,11,12,14},{0,1,4,5,6,8,9,12,14},{1,4,6,7,8,10,11,12,14}],![{0,1,6,7,8,9,10,12},{1,2,5,7,8,9,11,13},{0,2,5,6,10,11,12,13},{0,1,2,5,6,7,9,10,13},{0,2,7,8,9,10,11,12,13}]] z.2

def rowMiss (z : PetersenVertex) : Row → Fin 3 :=
  if z.1 then ![![2,1,1,0,0,2],![0,2,1,1,0,2],![1,1,2,0,0,2],![0,1,1,2,0,2],![0,0,1,1,2,2]] z.2
  else ![![2,1,0,1,0,2],![1,2,0,1,0,2],![0,1,2,0,1,2],![1,0,1,2,0,2],![0,1,0,1,2,2]] z.2

def rowSpan (z : PetersenVertex) : Row → Fin 5 :=
  if z.1 then ![![3,4,3,3,4,4],![4,3,4,3,3,4],![3,4,3,4,3,4],![3,3,4,3,4,4],![4,3,3,4,3,4]] z.2
  else ![![3,3,4,4,3,4],![3,3,3,4,4,4],![4,3,3,3,4,4],![4,4,3,3,3,4],![3,4,4,3,3,4]] z.2

def shortCycle (i : Fin 3) : Fin 5 := ⟨i.val,by omega⟩

def rowMember (p : Slot) (j : Row) : Bool := (rows p).1 == j || (rows p).2 == j

def surviving (z : PetersenVertex) (p : Slot) : Prop := (ends p).1 ≠ z ∧ (ends p).2 ≠ z
instance (z p) : Decidable (surviving z p) := inferInstanceAs (Decidable (_ ∧ _))

def rowChoice (z : PetersenVertex) (blocks : Fin 3 → Bool) (j : Row) : Fin 5 :=
  if blocks (rowMiss z j) then shortCycle (rowMiss z j) else rowSpan z j

def remainderChoice (blocks : Fin 3 → Bool) (i : Fin 3) : Fin 5 :=
  if blocks i then shortCycle i else if ∃ j : Fin 3, j < i ∧ blocks j = false then 4 else 3

set_option maxHeartbeats 6000000 in
theorem local_degrees : ∀ z l v,
    ((univ : Finset (Fin 3)).filter (fun i => around v i ∈ cycles z l)).card =
      if v = z ∨ (∃ i : Fin 3, l = shortCycle i ∧ v = neighbor z i) then 0 else 2 := by decide

theorem cycles_survive : ∀ z l p, p ∈ cycles z l → surviving z p := by decide

theorem row_misses : ∀ z j i, rowMember (around z i) j = true ↔ rowMiss z j = i := by decide

set_option maxHeartbeats 6000000 in
theorem row_extends : ∀ z j p, surviving z p → rowMember p j = true →
    p ∈ cycles z (shortCycle (rowMiss z j)) ∧ p ∈ cycles z (rowSpan z j) := by decide

theorem chosen_extends (z) (blocks : Fin 3 → Bool) (j p) (keep : surviving z p)
    (member : rowMember p j = true) : p ∈ cycles z (rowChoice z blocks j) := by
  obtain ⟨h,k⟩ := row_extends z j p keep member
  unfold rowChoice
  split <;> assumption

theorem row_omits : ∀ z blocks j i,
    rowChoice z blocks j = shortCycle i ↔ blocks i = true ∧ rowMiss z j = i := by decide

theorem remainder_omits : ∀ blocks j i,
    remainderChoice blocks j = shortCycle i ↔ blocks i = true ∧ j = i := by decide

set_option maxHeartbeats 6000000 in
theorem remainder_covers : ∀ z blocks p, surviving z p → ∃ j, p ∈ cycles z (remainderChoice blocks j) := by
  decide

end Overfull.V64.CriticalPetersen
