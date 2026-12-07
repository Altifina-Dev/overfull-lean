import Overfull.V69PaletteCirculationDirections
import Overfull.V69PaletteCirculationSlotCounts
import Overfull.V69PaletteCirculationTriangles

/-! The individually named arcs in the directed extension. Each triangle
position owns a different arc. Opposite directions on each auxiliary link
are padded to the same size, with a second permanent copy of each block. -/

namespace Overfull.V69.Palette.Circulation
open Finset
open scoped Classical

structure Frame (E I X : Type*) where
  corners : I → (X × X) × X
  old : I × Fin 3 → Option E
  origin : E → I × Fin 3
  old_iff : ∀ q e, old q = some e ↔ origin e = q

namespace Frame

variable {E I X : Type*} [Fintype I] [DecidableEq X] (F : Frame E I X)

abbrev Priv := {q : I × Fin 3 // F.old q = none}

def endAt (q : I × Fin 3) := side (F.corners q.1) q.2
def privateEnds (p : F.Priv) := F.endAt p.val

noncomputable abbrev span := widthOf (key F.privateEnds) (backwards F.privateEnds)
abbrev Arc := Arcs (E := E) F.span

noncomputable def readPos : F.Arc → Option (I × Fin 3)
  | .inl e => some (F.origin e)
  | .inr a => (decode (key F.privateEnds) (backwards F.privateEnds) a).map Subtype.val

noncomputable def place (q : I × Fin 3) : F.Arc :=
  match h : F.old q with
  | none => .inr (encode (key F.privateEnds) (backwards F.privateEnds) ⟨q,h⟩)
  | some e => .inl e

theorem read_place (q : I × Fin 3) : F.readPos (F.place q) = some q := by
  unfold place
  split
  · simp [readPos,decode_encode]
  · rename_i e eq
    exact congrArg some ((F.old_iff q e).mp eq)

theorem place_read {a : F.Arc} {q : I × Fin 3} (eq : F.readPos a = some q) : F.place q = a := by
  cases a with
  | inl e =>
    obtain rfl := Option.some.inj eq
    have present := (F.old_iff (F.origin e) e).mpr rfl
    unfold place
    split
    · rename_i h; rw [present] at h; contradiction
    · rename_i q h; exact congrArg Sum.inl (Option.some.inj (h.symm.trans present))
  | inr a =>
    change Option.map Subtype.val (decode _ _ a) = some q at eq
    cases h : decode (key F.privateEnds) (backwards F.privateEnds) a with
    | none => simp [h] at eq
    | some p =>
      have qeq : p.val=q := by simpa [h] using eq
      subst q
      unfold place
      split
      · exact congrArg Sum.inr (encode_of_decode _ _ a p h)
      · rename_i e wrong; rw [p.property] at wrong; contradiction

theorem place_injective : Function.Injective F.place := by
  intro p q eq
  have H := congrArg F.readPos eq
  simpa only [read_place,Option.some.injEq] using H

noncomputable def owner (a : F.Arc) := (F.readPos a).map Prod.fst

theorem owner_iff (a : F.Arc) (i : I) : F.owner a = some i ↔ ∃ j, F.place (i,j)=a := by
  constructor
  · intro h
    cases eq : F.readPos a with
    | none => simp [owner,eq] at h
    | some p =>
      have e : p.1=i := by simpa [owner,eq] using h
      subst i
      exact ⟨p.2,F.place_read eq⟩
  · rintro ⟨j,rfl⟩
    simp [owner,read_place]

noncomputable def arcEnds : F.Arc → X × X
  | .inl e => F.endAt (F.origin e)
  | .inr ⟨l,z⟩ => ordered l (polarity z)

theorem ends_place (q : I × Fin 3) : F.arcEnds (F.place q) = F.endAt q := by
  unfold place
  split
  · rename_i eq
    let p : F.Priv := ⟨q,eq⟩
    have d := direction F.privateEnds p
    have pol {n : ℕ} (b : Bool) (u : Slots n) : polarity (port b u) = b := by cases b <;> rfl
    simp only [arcEnds,encode,pol]
    exact d
  · rename_i e eq
    exact congrArg F.endAt ((F.old_iff q e).mp eq)

theorem slot_counts (select : I → Prop) (l : Sym2 X) (b : Bool) :
    (univ.filter (fun j => used F.span F.owner select (.inr ⟨l,port b (true,j)⟩))).card =
      ((bucket (key F.privateEnds) (backwards F.privateEnds) l b).filter
        (fun p => select p.val.1)).card := by
  apply used_slots (key F.privateEnds) (backwards F.privateEnds) (fun p => p.val.1) F.owner _ select l b
  intro a
  simp [owner,readPos,Function.comp_def]

variable {k : ℕ} (Q : ∀ l, Templates k (F.span l))

noncomputable def members : I ⊕ ListedDigons F.span Q → Set F.Arc :=
  family F.span Q F.owner

theorem exact_cover (S : Set E) (select : I → Prop)
    (old : ∀ e, select (F.origin e).1 ↔ e ∈ S)
    (balanced : ∀ l, ((bucket (key F.privateEnds) (backwards F.privateEnds) l false).filter
      (fun p => select p.val.1)).card = ((bucket (key F.privateEnds) (backwards F.privateEnds) l true).filter
        (fun p => select p.val.1)).card) :
    ∃ choice, ExactCover (family F.span Q F.owner) choice (Sum.elim S (fun _ => True)) := by
  apply complete_padding F.span Q F.owner select S
  · intro e
    simpa [used,owner,readPos] using old e
  · intro l j
    constructor <;> rfl
  · intro l
    exact (F.slot_counts select l false).trans ((balanced l).trans (F.slot_counts select l true).symm)

end Frame
end Overfull.V69.Palette.Circulation
