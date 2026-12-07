import Overfull.V69PaletteCirculationTemplates
import Overfull.Absorption

/-! The fixed digons on the auxiliary links, including the permanent arcs.
Unused optional arcs in the two directions need only have equal cardinality. -/

namespace Overfull.V69.Palette.Circulation
open Finset Overfull.V69.Palette.Template
open scoped Classical

abbrev Slots (n : ℕ) := Bool × Fin n
abbrev Ports (n : ℕ) := Slots n ⊕ Slots n

variable {k n : ℕ} (T : Templates k n)

abbrev Digons := {p : Slots n × Slots n // T.graph p.1 p.2}

def digonEnds (d : Digons T) : Set (Ports n) :=
  {z | z = .inl d.val.1 ∨ z = .inr d.val.2}

def remains (A B : Finset (Fin n)) : Set (Ports n) :=
  Sum.elim (fun x => x ∈ retained A) (fun y => y ∈ retained B)

theorem digon_cover (A B : Finset (Fin n)) (equal : A.card=B.card) :
    ∃ use : Digons T → Prop, ExactCover (digonEnds T) use (remains A B) := by
  obtain ⟨f,good⟩ := T.matchable A B equal
  let d (x : retained A) : Digons T := ⟨(x.val,(f x).val),good x⟩
  let use (z : Digons T) := ∃ x, z = d x
  refine ⟨use,?_,?_⟩
  · rintro z ⟨x,rfl⟩ p (rfl | rfl)
    · exact x.property
    · exact (f x).property
  · rintro (x|y) mem
    · let u : retained A := ⟨x,mem⟩
      refine ⟨d u,⟨⟨u,rfl⟩,Or.inl rfl⟩,?_⟩
      rintro _ ⟨⟨u',rfl⟩,eq | bad⟩
      · exact congrArg d (Subtype.ext (Sum.inl.inj eq).symm)
      · cases bad
    · let v : retained B := ⟨y,mem⟩
      let u := f.symm v
      have fv : f u = v := f.apply_symm_apply v
      refine ⟨d u,⟨⟨u,rfl⟩,Or.inr (congrArg Sum.inr (congrArg Subtype.val fv).symm)⟩,?_⟩
      rintro _ ⟨⟨u',rfl⟩,bad | eq⟩
      · cases bad
      · exact congrArg d (f.injective ((Subtype.ext (Sum.inr.inj eq).symm).trans fv.symm))

theorem digon_frequency (z : Ports n) : (univ.filter (fun d : Digons T => z ∈ digonEnds T d)).card ≤ k := by
  cases z with
  | inl u =>
    apply le_trans _ (T.left u)
    apply card_le_card_of_injOn (fun d : Digons T => d.val.2)
    · intro d hd
      rcases (mem_filter.mp hd).2 with eq | nope
      · exact mem_filter.mpr ⟨mem_univ _,(Sum.inl.inj eq).symm ▸ d.property⟩
      · cases nope
    · intro a ha b hb eq
      have fst (c : Digons T) (h : Sum.inl u ∈ digonEnds T c) : u=c.val.1 :=
        Sum.inl.inj (h.resolve_right (by simp))
      exact Subtype.ext (Prod.ext ((fst a (mem_filter.mp ha).2).symm.trans (fst b (mem_filter.mp hb).2)) eq)
  | inr v =>
    apply le_trans _ (T.right v)
    apply card_le_card_of_injOn (fun d : Digons T => d.val.1)
    · intro d hd
      rcases (mem_filter.mp hd).2 with nope | eq
      · cases nope
      · exact mem_filter.mpr ⟨mem_univ _,(Sum.inr.inj eq).symm ▸ d.property⟩
    · intro a ha b hb eq
      have snd (c : Digons T) (h : Sum.inr v ∈ digonEnds T c) : v=c.val.2 :=
        Sum.inr.inj (h.resolve_left (by simp))
      exact Subtype.ext (Prod.ext eq ((snd a (mem_filter.mp ha).2).symm.trans (snd b (mem_filter.mp hb).2)))

theorem retained_iff (A : Finset (Fin n)) (p : Slots n) :
    p ∈ retained A ↔ p.1 = false ∨ p.2 ∈ A := by
  rcases p with ⟨b,i⟩
  cases b
  · exact ⟨fun _ => Or.inl rfl,fun _ => permanent A i⟩
  · constructor
    · intro h
      rcases mem_union.mp h with l | r
      · obtain ⟨_,_,wrong⟩ := mem_map.mp l
        exact Bool.noConfusion (congrArg Prod.fst wrong)
      · obtain ⟨j,hj,eq⟩ := mem_map.mp r
        exact Or.inr ((show j=i from congrArg Prod.snd eq) ▸ hj)
    · exact fun h => mem_union_right _ (mem_map.mpr ⟨i,h.resolve_left (by simp),rfl⟩)

theorem digon_exists (z : Ports n) : ∃ d : Digons T, z ∈ digonEnds T d := by
  obtain ⟨use,cover⟩ := digon_cover T univ univ rfl
  have yes : z ∈ remains univ univ := by
    rcases z with p | p <;> exact (retained_iff univ p).mpr (Or.inr (mem_univ _))
  obtain ⟨d,hd,_⟩ := cover.2 z yes
  exact ⟨d,hd.2⟩

end Overfull.V69.Palette.Circulation
