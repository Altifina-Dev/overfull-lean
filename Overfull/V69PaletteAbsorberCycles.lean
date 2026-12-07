import Overfull.V69PaletteCirculation

/-! Each member has at most three positions in cyclic order and at most
one original arc. The conclusions use only the circulation lemma. -/

namespace Overfull.V69.Palette.Absorber
open Circulation Finset
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] {D : Extension V E} {t h : E → V} {β : ℕ}
variable (H : D.Valid t h β)

include H in
theorem one_original (i : D.I) : {e : E | Sum.inl e ∈ D.listed i}.Subsingleton := by
  intro e he f hf
  obtain ⟨w,_,_,_,slot,range,ends⟩ := H.third e i he
  have pos (x : E) (hx : Sum.inl x ∈ D.listed i) : slot 0=Sum.inl x := by
    rw [←range] at hx
    obtain ⟨j,hj⟩ := hx
    have d := ends j
    rw [hj,H.original] at d
    fin_cases j
    · exact hj
    · have eq := congrArg Prod.snd d; cases eq
    · have eq := congrArg Prod.fst d; cases eq
  exact Sum.inl.inj ((pos _ he).symm.trans (pos _ hf))

structure Positions (i : D.I) where
  S : Type
  [finite : Fintype S]
  slot : S ↪ E ⊕ D.A
  image : Set.range slot = D.listed i
  next : Equiv.Perm S
  nontrivial : ∀ a,next a≠a
  adjacent : ∀ a, (D.ends (slot a)).2=(D.ends (slot (next a))).1
  short : Fintype.card S ≤ 3

attribute [instance] Positions.finite

include H in
theorem positions (i : D.I) : Nonempty (Positions (D := D) i) := by
  rcases H.cycle i with ⟨p,_,_,_,slot,range,ends⟩ | ⟨a,b,ne,_,rev,set⟩
  · let step := Equiv.addRight (1 : Fin 3)
    refine ⟨⟨Fin 3,slot,range,step,fun i => by fin_cases i <;> decide,?_,by decide⟩⟩
    intro i
    rw [ends,ends]
    fin_cases i <;> rfl
  · let slot : Bool ↪ E ⊕ D.A := ⟨fun z => if z then b else a,fun x y eq => by
      cases x <;> cases y <;> first | rfl | exact (ne eq).elim | exact (ne eq.symm).elim⟩
    let next : Equiv.Perm Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
    refine ⟨⟨Bool,slot,?_,next,by decide,?_,by decide⟩⟩
    · rw [set]
      ext e
      constructor
      · rintro ⟨v,rfl⟩
        cases v
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨false,rfl⟩
        · exact ⟨true,rfl⟩
    · intro v
      cases v
      · exact (congrArg Prod.fst rev).symm
      · exact congrArg Prod.snd rev

end Overfull.V69.Palette.Absorber
