import Overfull.V69PaletteCirculationPadding

/-! Addressing individual private arc occurrences in the optional blocks.
Padding gives four times the larger of the two directional counts on a link. -/

namespace Overfull.V69.Palette.Circulation
open Finset
open scoped Classical

variable {P L : Type*} [Fintype P] [DecidableEq L]

def bucket (key : P → L) (rev : P → Bool) (l : L) (b : Bool) :=
  univ.filter (fun p => key p=l ∧ rev p=b)

def widthOf (key : P → L) (rev : P → Bool) (l : L) :=
  max (bucket key rev l false).card (bucket key rev l true).card

private theorem fits (key : P → L) (rev : P → Bool) (l : L) (b : Bool) :
    (bucket key rev l b).card ≤ widthOf key rev l := by
  cases b
  · exact le_max_left ..
  · exact le_max_right ..

noncomputable def writeSlot (key : P → L) (rev : P → Bool) (l : L) (b : Bool) :
    bucket key rev l b ↪ Fin (widthOf key rev l) :=
  (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (by simpa only [Fintype.card_coe] using fits key rev l b))

noncomputable def readSlot (key : P → L) (rev : P → Bool) (l : L) (b : Bool)
    (j : Fin (widthOf key rev l)) : Option P :=
  if h : ∃ q, writeSlot key rev l b q = j then some h.choose.val else none

theorem readSlot_eq (key : P → L) (rev : P → Bool) (l : L) (b : Bool)
    (j : Fin (widthOf key rev l)) (q : P) :
    readSlot key rev l b j = some q ↔ ∃ u : bucket key rev l b, u.val=q ∧ writeSlot key rev l b u=j := by
  dsimp only [readSlot]
  split_ifs with h
  · constructor
    · intro eq
      exact ⟨h.choose,Option.some.inj eq,h.choose_spec⟩
    · rintro ⟨u,rfl,hu⟩
      exact congrArg (fun z : bucket key rev l b => some z.val) ((writeSlot ..).injective (h.choose_spec.trans hu.symm))
  · constructor
    · intro wrong
      cases wrong
    · rintro ⟨u,_,eq⟩
      exact (h ⟨u,eq⟩).elim

def port {n : ℕ} (b : Bool) (u : Slots n) : Ports n := if b then .inr u else .inl u

def polarity {n : ℕ} : Ports n → Bool := Sum.elim (fun _ => false) (fun _ => true)
def position {n : ℕ} : Ports n → Slots n := Sum.elim id id

theorem port_eta {n : ℕ} (z : Ports n) : port (polarity z) (position z) = z := by cases z <;> rfl

noncomputable def encode (key : P → L) (rev : P → Bool) (p : P) : AuxCopies (widthOf key rev) :=
  ⟨key p,port (rev p) (true,writeSlot key rev _ _ ⟨p,mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩)⟩

noncomputable def decode (key : P → L) (rev : P → Bool) (c : AuxCopies (widthOf key rev)) : Option P :=
  if (position c.2).1 then readSlot key rev c.1 (polarity c.2) (position c.2).2 else none

theorem decode_encode (key : P → L) (rev : P → Bool) (p : P) :
    decode key rev (encode key rev p) = some p := by
  have one {n : ℕ} (b : Bool) (u : Slots n) : polarity (port b u) = b ∧ position (port b u)=u := by
    cases b <;> exact ⟨rfl,rfl⟩
  simp only [decode,encode,(one ..).1,(one ..).2]
  exact (readSlot_eq ..).mpr ⟨_,rfl,rfl⟩

theorem encode_of_decode (key : P → L) (rev : P → Bool) (c : AuxCopies (widthOf key rev))
    (q : P) (h : decode key rev c = some q) : encode key rev q = c := by
  have addr (p : P) (l : L) (b : Bool) (hp : p ∈ bucket key rev l b) (hl : key p=l)
      (hb : rev p=b) : encode key rev p =
        ⟨l,port b (true,writeSlot key rev l b ⟨p,hp⟩)⟩ := by subst l; subst b; rfl
  rcases c with ⟨l,⟨b,j⟩ | ⟨b,j⟩⟩ <;> cases b <;> first | contradiction | skip
  all_goals
    obtain ⟨⟨p,hp⟩,rfl,hj⟩ := (readSlot_eq ..).mp h
    obtain ⟨hk,hr⟩ := (mem_filter.mp hp).2
    dsimp only [polarity,position,Sum.elim] at hk hr hj
    rw [addr p l _ hp hk hr]
    dsimp only [polarity,position,Sum.elim] at *
    rw [hj]
    rfl

theorem chosen_slots (key : P → L) (rev : P → Bool) (l : L) (b : Bool) (keep : P → Prop) :
    (univ.filter (fun j => ∃ p, keep p ∧ readSlot key rev l b j = some p)).card =
      ((bucket key rev l b).filter keep).card := by
  classical
  let S := (univ : Finset (bucket key rev l b)).filter (fun u => keep u.val)
  have fwd : univ.filter (fun j => ∃ p, keep p ∧ readSlot key rev l b j = some p) =
      S.image (writeSlot key rev l b) := by
    ext j
    constructor
    · intro hj
      obtain ⟨p,hp,read⟩ := (mem_filter.mp hj).2
      obtain ⟨u,rfl,eq⟩ := (readSlot_eq ..).mp read
      exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hp⟩,eq⟩
    · intro hj
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
      exact mem_filter.mpr ⟨mem_univ _,u.val,(mem_filter.mp hu).2,
        (readSlot_eq ..).mpr ⟨u,rfl,rfl⟩⟩
  rw [fwd,card_image_of_injective _ (writeSlot ..).injective]
  have sub : S.image Subtype.val = (bucket key rev l b).filter keep := by
    ext p
    simp [S,and_comm]
  rw [←sub,card_image_of_injective _ Subtype.val_injective]

end Overfull.V69.Palette.Circulation
