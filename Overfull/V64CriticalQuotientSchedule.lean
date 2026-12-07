import Overfull.V64CriticalPetersenCycles

/-! The d cycles of Corollary 12.1(2): one for each of the d−3
Petersen matching summands and three for the simple Petersen remainder.
Occurrences dominate the multiplicity on every surviving pair, and an
expanded neighbor of z is omitted exactly as many times as its deleted bundle. -/

namespace Overfull.V64.CriticalPetersen

open Finset PetersenWeights OutsideAttachments
open scoped Classical
set_option backward.isDefEq.respectTransparency false

abbrev Index (c : Row → ℕ) := Fin 3 ⊕ ((j : Row) × Fin (c j))

def schedule (z : PetersenVertex) (blocks : Fin 3 → Bool) (c : Row → ℕ) : Index c → Fin 5 :=
  Sum.elim (remainderChoice blocks) (fun t => rowChoice z blocks t.1)

theorem index_card (c : Row → ℕ) : Fintype.card (Index c) = 3 + ∑ j, c j := by
  simp [Index,Fintype.card_sigma]

private theorem weighted_count (c : Row → ℕ) (p : Slot) :
    (∑ j, if rowMember p j = true then c j else 0) = c (rows p).1+c (rows p).2 := by
  have two : (univ.filter fun j => rowMember p j = true) = {(rows p).1,(rows p).2} :=
    (show ∀ p : Slot, (univ.filter fun j => rowMember p j = true) = {(rows p).1,(rows p).2} by decide) p
  have ne := (show ∀ p : Slot, (rows p).1 ≠ (rows p).2 by decide) p
  rw [← sum_filter,two,sum_insert (by simpa using ne),sum_singleton]

private theorem count_schedule (z : PetersenVertex) (blocks : Fin 3 → Bool) (c : Row → ℕ)
    (P : Fin 5 → Prop) [DecidablePred P] :
    (univ.filter (fun i : Index c => P (schedule z blocks c i))).card =
      (univ.filter (fun i : Fin 3 => P (remainderChoice blocks i))).card +
      ∑ j, if P (rowChoice z blocks j) then c j else 0 := by
  calc _ = ∑ i : Index c, if P (schedule z blocks c i) then 1 else 0 := card_filter _ _
       _ = _ := ?_
  rw [Fintype.sum_sum_type,Fintype.sum_sigma,card_filter]
  simp only [schedule,Sum.elim_inl,Sum.elim_inr]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : P (rowChoice z blocks i) <;> simp [h]

theorem occurrences (z : PetersenVertex) (blocks : Fin 3 → Bool) (c : Row → ℕ)
    (p : Slot) (keep : surviving z p) :
    1+c (rows p).1+c (rows p).2 ≤
      (univ.filter (fun i : Index c => p ∈ cycles z (schedule z blocks c i))).card := by
  rw [count_schedule z blocks c (fun l => p ∈ cycles z l)]
  obtain ⟨i,hi⟩ := remainder_covers z blocks p keep
  have one := card_pos.mpr (show (univ.filter (fun i : Fin 3 => p ∈ cycles z (remainderChoice blocks i))).Nonempty
    from ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
  have row : (∑ j, if rowMember p j = true then c j else 0) ≤
      ∑ j, if p ∈ cycles z (rowChoice z blocks j) then c j else 0 := by
    apply sum_le_sum
    intro j _
    by_cases h : rowMember p j = true
    · simp [h,chosen_extends z blocks j p keep h]
    · simp [h]
  rw [weighted_count] at row
  omega

theorem omissions (z : PetersenVertex) (blocks : Fin 3 → Bool) (c : Row → ℕ) (i : Fin 3)
    (block : blocks i = true) :
    (univ.filter (fun t : Index c => schedule z blocks c t = shortCycle i)).card =
    1+c (rows (around z i)).1+c (rows (around z i)).2 := by
  rw [count_schedule z blocks c (fun l => l = shortCycle i)]
  have rem : univ.filter (fun j => remainderChoice blocks j = shortCycle i) = {i} := by
    ext j
    simp [remainder_omits,block]
  have row (j : Row) : rowChoice z blocks j = shortCycle i ↔ rowMember (around z i) j = true := by
    rw [row_omits,row_misses,block]
    simp
  simp only [rem,card_singleton,row,weighted_count,Nat.add_assoc]

end Overfull.V64.CriticalPetersen
