import Overfull.V64DetachmentSubset

/-! The state of the detachment in the proof of Lemma 7.2. The vertex `u`
of the auxiliary multigraph carries loops and edges to `z`. A state assigns
a position to every end at `u`: position `0` stands for the part of `u`
that is still to be split, and the other positions are the new vertices
already formed. Moving a set of ends from position `0` to a new position
is one step of the split. This file records how the counts change. -/

namespace Overfull.V64.Detachment

open Finset
open scoped Classical

/-- The ends at the vertex that is split: both ends of every loop and the
end at `u` of every edge to `z`. -/
abbrev Ends (Loop Single : Type) := (Loop × Bool) ⊕ Single

variable {Loop Single : Type} {m : ℕ}

/-- The loops of `Λ` with one end at `x` and the other end at `y`. -/
noncomputable def btw (f : Ends Loop Single → Fin (m+1)) (Λ : Finset Loop)
    (x y : Fin (m+1)) : Finset Loop :=
  Λ.filter fun ℓ => (f (.inl (ℓ,false)) = x ∧ f (.inl (ℓ,true)) = y) ∨
    (f (.inl (ℓ,false)) = y ∧ f (.inl (ℓ,true)) = x)

theorem mem_btw {f : Ends Loop Single → Fin (m+1)} {Λ : Finset Loop} {x y : Fin (m+1)}
    {ℓ : Loop} : ℓ ∈ btw f Λ x y ↔ ℓ ∈ Λ ∧
      ((f (.inl (ℓ,false)) = x ∧ f (.inl (ℓ,true)) = y) ∨
        (f (.inl (ℓ,false)) = y ∧ f (.inl (ℓ,true)) = x)) := by
  unfold btw
  rw [mem_filter]

theorem btw_comm (f : Ends Loop Single → Fin (m+1)) (Λ : Finset Loop) (x y : Fin (m+1)) :
    btw f Λ x y = btw f Λ y x := by
  ext ℓ
  rw [mem_btw,mem_btw]
  tauto

/-- Move the selected ends to a new position. -/
noncomputable def move (f : Ends Loop Single → Fin (m+1)) (S : Finset (Ends Loop Single))
    (pos : Fin (m+1)) (i : Ends Loop Single) : Fin (m+1) :=
  if i ∈ S then pos else f i

section Move

variable {f : Ends Loop Single → Fin (m+1)} {S : Finset (Ends Loop Single)} {pos : Fin (m+1)}

theorem move_of_mem {i : Ends Loop Single} (hi : i ∈ S) : move f S pos i = pos := by
  unfold move
  rw [ite_eq_left hi]

theorem move_of_notMem {i : Ends Loop Single} (hi : i ∉ S) : move f S pos i = f i := by
  unfold move
  rw [ite_eq_right hi]

theorem move_eq_pos (fresh : ∀ i, f i ≠ pos) {i : Ends Loop Single} :
    move f S pos i = pos ↔ i ∈ S := by
  by_cases hi : i ∈ S
  · rw [move_of_mem hi]
    exact ⟨fun _ => hi,fun _ => rfl⟩
  · rw [move_of_notMem hi]
    exact ⟨fun h => (fresh i h).elim,fun h => (hi h).elim⟩

theorem move_eq_of_ne {x : Fin (m+1)} (hx : x ≠ pos) {i : Ends Loop Single} :
    move f S pos i = x ↔ i ∉ S ∧ f i = x := by
  by_cases hi : i ∈ S
  · rw [move_of_mem hi]
    exact ⟨fun h => (hx h.symm).elim,fun h => (h.1 hi).elim⟩
  · rw [move_of_notMem hi]
    exact ⟨fun h => ⟨hi,h⟩,fun h => h.2⟩

theorem filter_move_pos (A : Finset (Ends Loop Single)) (fresh : ∀ i, f i ≠ pos) :
    (A.filter fun i => move f S pos i = pos) = A ∩ S := by
  ext i
  rw [mem_filter,mem_inter,move_eq_pos fresh]

theorem filter_move_other (A : Finset (Ends Loop Single)) {x : Fin (m+1)} (hx : x ≠ pos)
    (hx0 : x ≠ 0) (hS : ∀ i ∈ S, f i = 0) :
    (A.filter fun i => move f S pos i = x) = A.filter fun i => f i = x := by
  ext i
  rw [mem_filter,mem_filter,move_eq_of_ne hx]
  constructor
  · rintro ⟨hA,_,e⟩
    exact ⟨hA,e⟩
  · rintro ⟨hA,e⟩
    exact ⟨hA,fun hi => hx0 (e.symm.trans (hS i hi)),e⟩

theorem card_filter_move_zero (A : Finset (Ends Loop Single)) (hpos : pos ≠ 0)
    (hS : ∀ i ∈ S, f i = 0) :
    (A.filter fun i => move f S pos i = 0).card =
      (A.filter fun i => f i = 0).card - (A ∩ S).card := by
  have rest : (A.filter fun i => move f S pos i = 0) = (A.filter fun i => f i = 0) \ S := by
    ext i
    rw [mem_filter,mem_sdiff,mem_filter,move_eq_of_ne (Ne.symm hpos)]
    tauto
  have inter : (A.filter fun i => f i = 0) ∩ S = A ∩ S := by
    ext i
    rw [mem_inter,mem_inter,mem_filter]
    constructor
    · rintro ⟨⟨hA,_⟩,hi⟩
      exact ⟨hA,hi⟩
    · rintro ⟨hA,hi⟩
      exact ⟨⟨hA,hS i hi⟩,hi⟩
  have h := card_sdiff_add_card_inter (A.filter fun i => f i = 0) S
  rw [inter] at h
  rw [rest]
  omega

/-- An end of the loop was selected. -/
def touched (S : Finset (Ends Loop Single)) (ℓ : Loop) : Prop :=
  (.inl (ℓ,false) : Ends Loop Single) ∈ S ∨ (.inl (ℓ,true) : Ends Loop Single) ∈ S

theorem btw_move_zero_zero (Λ : Finset Loop) (hpos : pos ≠ 0) :
    btw (move f S pos) Λ 0 0 = (btw f Λ 0 0).filter fun ℓ => ¬ touched S ℓ := by
  ext ℓ
  rw [mem_filter,mem_btw,mem_btw,move_eq_of_ne (Ne.symm hpos),move_eq_of_ne (Ne.symm hpos)]
  unfold touched
  tauto

theorem btw_move_zero_pos (Λ : Finset Loop) (hpos : pos ≠ 0) (fresh : ∀ i, f i ≠ pos)
    (hS : ∀ i ∈ S, f i = 0)
    (single : ∀ ℓ, ¬ ((.inl (ℓ,false) : Ends Loop Single) ∈ S ∧
      (.inl (ℓ,true) : Ends Loop Single) ∈ S)) :
    btw (move f S pos) Λ 0 pos = (btw f Λ 0 0).filter fun ℓ => touched S ℓ := by
  ext ℓ
  rw [mem_filter,mem_btw,mem_btw,move_eq_of_ne (Ne.symm hpos),move_eq_of_ne (Ne.symm hpos),
    move_eq_pos fresh,move_eq_pos fresh]
  unfold touched
  have a0 := hS (.inl (ℓ,false))
  have a1 := hS (.inl (ℓ,true))
  have s := single ℓ
  tauto

theorem btw_move_zero_other (Λ : Finset Loop) {x : Fin (m+1)} (hx : x ≠ pos)
    (hpos : pos ≠ 0) :
    btw (move f S pos) Λ 0 x = (btw f Λ 0 x).filter fun ℓ => ¬ touched S ℓ := by
  ext ℓ
  rw [mem_filter,mem_btw,mem_btw,move_eq_of_ne (Ne.symm hpos),move_eq_of_ne (Ne.symm hpos),
    move_eq_of_ne hx,move_eq_of_ne hx]
  unfold touched
  tauto

theorem btw_move_pos_other (Λ : Finset Loop) {x : Fin (m+1)} (hx : x ≠ pos) (hx0 : x ≠ 0)
    (fresh : ∀ i, f i ≠ pos) (hS : ∀ i ∈ S, f i = 0) :
    btw (move f S pos) Λ pos x = (btw f Λ 0 x).filter fun ℓ => touched S ℓ := by
  ext ℓ
  rw [mem_filter,mem_btw,mem_btw,move_eq_pos fresh,move_eq_pos fresh,move_eq_of_ne hx,
    move_eq_of_ne hx]
  unfold touched
  have a0 := hS (.inl (ℓ,false))
  have a1 := hS (.inl (ℓ,true))
  have d0 : f (.inl (ℓ,false)) = 0 → f (.inl (ℓ,false)) = x → False :=
    fun h h' => hx0 (h'.symm.trans h)
  have d1 : f (.inl (ℓ,true)) = 0 → f (.inl (ℓ,true)) = x → False :=
    fun h h' => hx0 (h'.symm.trans h)
  tauto

theorem move_eq_iff_of_ne {z : Fin (m+1)} (hz : z ≠ pos) (hz0 : z ≠ 0)
    (hS : ∀ i ∈ S, f i = 0) {i : Ends Loop Single} : move f S pos i = z ↔ f i = z := by
  rw [move_eq_of_ne hz]
  exact ⟨fun h => h.2,fun h => ⟨fun hi => hz0 (h.symm.trans (hS i hi)),h⟩⟩

theorem btw_move_others (Λ : Finset Loop) {x y : Fin (m+1)} (hx : x ≠ pos) (hy : y ≠ pos)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hS : ∀ i ∈ S, f i = 0) :
    btw (move f S pos) Λ x y = btw f Λ x y := by
  ext ℓ
  rw [mem_btw,mem_btw,move_eq_iff_of_ne hx hx0 hS,move_eq_iff_of_ne hx hx0 hS,
    move_eq_iff_of_ne hy hy0 hS,move_eq_iff_of_ne hy hy0 hS]

theorem move_noLoop (fresh : ∀ i, f i ≠ pos)
    (single : ∀ ℓ, ¬ ((.inl (ℓ,false) : Ends Loop Single) ∈ S ∧
      (.inl (ℓ,true) : Ends Loop Single) ∈ S))
    (old : ∀ ℓ, f (.inl (ℓ,false)) = f (.inl (ℓ,true)) → f (.inl (ℓ,false)) = 0) (ℓ : Loop)
    (eq : move f S pos (.inl (ℓ,false)) = move f S pos (.inl (ℓ,true))) :
    move f S pos (.inl (ℓ,false)) = 0 := by
  by_cases h0 : (.inl (ℓ,false) : Ends Loop Single) ∈ S <;>
    by_cases h1 : (.inl (ℓ,true) : Ends Loop Single) ∈ S
  · exact (single ℓ ⟨h0,h1⟩).elim
  · rw [move_of_mem h0,move_of_notMem h1] at eq
    exact (fresh _ eq.symm).elim
  · rw [move_of_notMem h0,move_of_mem h1] at eq
    exact (fresh _ eq).elim
  · rw [move_of_notMem h0,move_of_notMem h1] at eq
    rw [move_of_notMem h0]
    exact old ℓ eq

end Move

variable [Fintype Loop] [Fintype Single]

/-- The loop ends of `Λ` whose other end is at `ν`. -/
noncomputable def endsAt (f : Ends Loop Single → Fin (m+1)) (Λ : Finset Loop)
    (ν : Fin (m+1)) : Finset (Ends Loop Single) :=
  univ.filter fun i => ∃ ℓ s, i = .inl (ℓ,s) ∧ ℓ ∈ Λ ∧ f (.inl (ℓ,!s)) = ν

theorem mem_endsAt {f : Ends Loop Single → Fin (m+1)} {Λ : Finset Loop} {ν : Fin (m+1)}
    {i : Ends Loop Single} :
    i ∈ endsAt f Λ ν ↔ ∃ ℓ s, i = .inl (ℓ,s) ∧ ℓ ∈ Λ ∧ f (.inl (ℓ,!s)) = ν := by
  unfold endsAt
  rw [mem_filter]
  exact ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩

theorem loopEnd_mem_endsAt {f : Ends Loop Single → Fin (m+1)} {Λ : Finset Loop}
    {ν : Fin (m+1)} {ℓ : Loop} {s : Bool} :
    (.inl (ℓ,s) : Ends Loop Single) ∈ endsAt f Λ ν ↔ ℓ ∈ Λ ∧ f (.inl (ℓ,!s)) = ν := by
  rw [mem_endsAt]
  constructor
  · rintro ⟨ℓ',s',eq,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj eq)
    exact h
  · intro h
    exact ⟨ℓ,s,rfl,h⟩

section Counts

variable {f : Ends Loop Single → Fin (m+1)} {S : Finset (Ends Loop Single)}

/-- The selected ends whose other end is at `ν` are as many as the loops
between `0` and `ν` with a selected end. -/
theorem card_endsAt_inter (Λ : Finset Loop) (ν : Fin (m+1)) (hS : ∀ i ∈ S, f i = 0)
    (single : ∀ ℓ ∈ btw f Λ 0 ν, ¬ ((.inl (ℓ,false) : Ends Loop Single) ∈ S ∧
      (.inl (ℓ,true) : Ends Loop Single) ∈ S)) :
    (endsAt f Λ ν ∩ S).card = ((btw f Λ 0 ν).filter fun ℓ => touched S ℓ).card := by
  have key (ℓ : Loop) : Sum.elim (fun p : Loop × Bool => some p.1) (fun _ : Single => none)
      (if (.inl (ℓ,false) : Ends Loop Single) ∈ S then (.inl (ℓ,false) : Ends Loop Single)
        else .inl (ℓ,true)) = some ℓ := by
    split_ifs <;> rfl
  symm
  apply card_bij (fun ℓ _ => if (.inl (ℓ,false) : Ends Loop Single) ∈ S
    then (.inl (ℓ,false) : Ends Loop Single) else .inl (ℓ,true))
  · intro ℓ hℓ
    obtain ⟨hb,ht⟩ := mem_filter.mp hℓ
    obtain ⟨hΛ,pair⟩ := mem_btw.mp hb
    by_cases h0 : (.inl (ℓ,false) : Ends Loop Single) ∈ S
    · rw [ite_eq_left h0]
      refine mem_inter.mpr ⟨loopEnd_mem_endsAt.mpr ⟨hΛ,?_⟩,h0⟩
      have z := hS _ h0
      rcases pair with ⟨_,e⟩ | ⟨e0,e1⟩
      · exact e
      · exact e1.trans (z.symm.trans e0)
    · rw [ite_eq_right h0]
      have h1 : (.inl (ℓ,true) : Ends Loop Single) ∈ S := ht.resolve_left h0
      refine mem_inter.mpr ⟨loopEnd_mem_endsAt.mpr ⟨hΛ,?_⟩,h1⟩
      have z := hS _ h1
      rcases pair with ⟨e0,e1⟩ | ⟨e0,_⟩
      · exact e0.trans (z.symm.trans e1)
      · exact e0
  · intro ℓ _ ℓ' _ eq
    have h := congrArg (Sum.elim (fun p : Loop × Bool => some p.1) (fun _ : Single => none)) eq
    rw [key ℓ,key ℓ'] at h
    exact Option.some.inj h
  · intro i hi
    obtain ⟨hE,hiS⟩ := mem_inter.mp hi
    obtain ⟨ℓ,s,rfl,hΛ,e⟩ := mem_endsAt.mp hE
    have z := hS _ hiS
    cases s
    · have hb : ℓ ∈ btw f Λ 0 ν := mem_btw.mpr ⟨hΛ,Or.inl ⟨z,e⟩⟩
      exact ⟨ℓ,mem_filter.mpr ⟨hb,Or.inl hiS⟩,ite_eq_left hiS⟩
    · have hb : ℓ ∈ btw f Λ 0 ν := mem_btw.mpr ⟨hΛ,Or.inr ⟨e,z⟩⟩
      have h0 : (.inl (ℓ,false) : Ends Loop Single) ∉ S := fun h0 => single ℓ hb ⟨h0,hiS⟩
      exact ⟨ℓ,mem_filter.mpr ⟨hb,Or.inr hiS⟩,ite_eq_right h0⟩

/-- Each loop with both ends at `0` has two ends there. -/
theorem card_endsAt_zero (Λ : Finset Loop) :
    (endsAt f Λ 0 ∩ univ.filter fun i => f i = 0).card = 2 * (btw f Λ 0 0).card := by
  have eq : endsAt f Λ 0 ∩ (univ.filter fun i => f i = 0) =
      ((btw f Λ 0 0) ×ˢ (univ : Finset Bool)).map ⟨Sum.inl,Sum.inl_injective⟩ := by
    ext i
    rw [mem_inter,mem_filter,mem_map]
    constructor
    · rintro ⟨hE,_,z⟩
      obtain ⟨ℓ,s,rfl,hΛ,e⟩ := mem_endsAt.mp hE
      refine ⟨(ℓ,s),mem_product.mpr ⟨mem_btw.mpr ⟨hΛ,?_⟩,mem_univ _⟩,rfl⟩
      cases s
      · exact Or.inl ⟨z,e⟩
      · exact Or.inl ⟨e,z⟩
    · rintro ⟨⟨ℓ,s⟩,hp,eq⟩
      have eq' : i = .inl (ℓ,s) := eq.symm
      subst eq'
      obtain ⟨hb,_⟩ := mem_product.mp hp
      obtain ⟨hΛ,pair⟩ := mem_btw.mp hb
      have both : f (.inl (ℓ,false)) = 0 ∧ f (.inl (ℓ,true)) = 0 := by
        rcases pair with h | h <;> exact h
      cases s
      · exact ⟨loopEnd_mem_endsAt.mpr ⟨hΛ,both.2⟩,mem_univ _,both.1⟩
      · exact ⟨loopEnd_mem_endsAt.mpr ⟨hΛ,both.1⟩,mem_univ _,both.2⟩
  rw [eq,card_map,card_product,card_univ,Fintype.card_bool,Nat.mul_comm]

/-- Each loop between `0` and another position has one end at `0`. -/
theorem card_endsAt_open (Λ : Finset Loop) {ν : Fin (m+1)} (hν : ν ≠ 0) :
    (endsAt f Λ ν ∩ univ.filter fun i => f i = 0).card = (btw f Λ 0 ν).card := by
  rw [card_endsAt_inter Λ ν (fun i hi => (mem_filter.mp hi).2) ?_]
  · congr 1
    apply filter_true_of_mem
    intro ℓ hℓ
    obtain ⟨_,pair⟩ := mem_btw.mp hℓ
    rcases pair with ⟨e,_⟩ | ⟨_,e⟩
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,e⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _,e⟩)
  · rintro ℓ hℓ ⟨h0,h1⟩
    obtain ⟨_,pair⟩ := mem_btw.mp hℓ
    have z0 := (mem_filter.mp h0).2
    have z1 := (mem_filter.mp h1).2
    rcases pair with ⟨_,e⟩ | ⟨e,_⟩
    · exact hν (e.symm.trans z1)
    · exact hν (e.symm.trans z0)

end Counts

end Overfull.V64.Detachment
