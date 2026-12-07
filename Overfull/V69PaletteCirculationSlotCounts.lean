import Overfull.V69PaletteCirculationSlots

/-! Counting used arc slots after reading back the triangle that owns a
private position. -/

namespace Overfull.V69.Palette.Circulation
open Finset
open scoped Classical

variable {E P L I : Type*} [Fintype P] [DecidableEq L]
variable (addr : P → L) (rev : P → Bool) (who : P → I)
variable (owner : Arcs (E := E) (widthOf addr rev) → Option I)

theorem used_slots (read : ∀ a, owner (.inr a) = (decode addr rev a).map who)
    (sel : I → Prop) (l : L) (b : Bool) :
    (univ.filter (fun j => used (widthOf addr rev) owner sel (.inr ⟨l,port b (true,j)⟩))).card =
      ((bucket addr rev l b).filter (fun p => sel (who p))).card := by
  have one (j : Fin (widthOf addr rev l)) : polarity (port b (true,j))=b ∧
      position (port b (true,j))=(true,j) := by cases b <;> exact ⟨rfl,rfl⟩
  have hit (j : Fin (widthOf addr rev l)) :
      used (widthOf addr rev) owner sel (.inr ⟨l,port b (true,j)⟩) ↔
      ∃ p, sel (who p) ∧ readSlot addr rev l b j = some p := by
    simp only [used,read,decode,(one j).1,(one j).2,ite_true]
    cases eq : readSlot addr rev l b j with
    | none => simp
    | some p => simp [eq_comm]
  have eq : (univ.filter (fun j => used (widthOf addr rev) owner sel (.inr ⟨l,port b (true,j)⟩))) =
      univ.filter (fun j => ∃ p, sel (who p) ∧ readSlot addr rev l b j = some p) := by
    ext j; simp only [mem_filter,mem_univ,true_and,hit]
  exact (congrArg Finset.card eq).trans (chosen_slots addr rev l b (fun p => sel (who p)))

end Overfull.V69.Palette.Circulation
