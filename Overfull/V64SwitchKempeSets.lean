import Overfull.V64SwitchLinks

/-! Interchanging two colors on a union of alternating components of a
multigraph, described by its set of vertices, and the resulting change of the
coverage parities. This is the tool for the switches in the proof of
Theorem 4.1 (TeX lines 2126–2151): "interchange the colors on the paths";
"the switches preserve properness"; a switch changes the coverage of the two
colors exactly at the ends of the switched paths. -/

set_option autoImplicit false

namespace Overfull.V64.Kempe

open Finset
open scoped Classical

/-- A count changes parity with the number of places where a property is
toggled. -/
theorem card_filter_toggle {α : Type*} (s : Finset α) (p q t : α → Prop)
    [DecidablePred p] [DecidablePred q] [DecidablePred t]
    (h : ∀ x ∈ s, (p x ↔ ¬ (q x ↔ t x))) :
    (s.filter p).card % 2 = ((s.filter q).card + (s.filter t).card) % 2 := by
  have key : (s.filter p).card + 2 * (s.filter fun x => q x ∧ t x).card =
      (s.filter q).card + (s.filter t).card := by
    rw [card_filter,card_filter,card_filter,card_filter,mul_sum,← sum_add_distrib,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    have hp := h x hx
    by_cases hq : q x <;> by_cases ht : t x <;> simp_all
  omega

/-- The number of the elements of a pair with a property. -/
theorem pair_count {α : Type*} [DecidableEq α] (p : α → Prop) [DecidablePred p] {x y : α}
    (ne : x ≠ y) :
    (({x,y} : Finset α).filter p).card = (if p x then 1 else 0) + (if p y then 1 else 0) := by
  rw [card_filter,sum_pair ne]

variable {W F C : Type*} {H : Multigraph W F}

/-- A set of vertices that contains both ends or neither end of every copy
of the two colors: a union of alternating components. -/
def Closed (f : Coloring H C) (a b : C) (S : Finset W) : Prop :=
  ∀ e, active f a b e → ((H.ends e).1 ∈ S ↔ (H.ends e).2 ∈ S)

theorem Closed.incident_iff {f : Coloring H C} {a b : C} {S : Finset W}
    (closed : Closed f a b S) {e : F} (act : active f a b e) {x y : W}
    (hx : H.Incident x e) (hy : H.Incident y e) : x ∈ S ↔ y ∈ S := by
  have h := closed e act
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · rw [hx,hy]
  · rw [hx,hy]
    exact h
  · rw [hx,hy]
    exact h.symm
  · rw [hx,hy]

theorem Closed.union {f : Coloring H C} {a b : C} {S T : Finset W}
    (hS : Closed f a b S) (hT : Closed f a b T) : Closed f a b (S ∪ T) := by
  intro e act
  rw [mem_union,mem_union,hS e act,hT e act]

/-- A set is closed if every copy of the two colors at one of its vertices
has all its ends in the set. -/
theorem closed_of_local {f : Coloring H C} {a b : C} {S : Finset W}
    (h : ∀ x ∈ S, ∀ e, H.Incident x e → active f a b e → ∀ y, H.Incident y e → y ∈ S) :
    Closed f a b S := by
  intro e act
  exact ⟨fun h1 => h _ h1 e (Or.inl rfl) act _ (Or.inr rfl),
    fun h2 => h _ h2 e (Or.inr rfl) act _ (Or.inl rfl)⟩

/-- Both ends of a copy lie in a set that contains two distinct vertices of it. -/
theorem mem_of_ends {S : Finset W} {p q : W} {e : F} (hp : H.Incident p e)
    (hq : H.Incident q e) (ne : p ≠ q) (ps : p ∈ S) (qs : q ∈ S) {y : W}
    (hy : H.Incident y e) : y ∈ S := by
  rcases H.eq_or_eq_otherEnd hp hy with h | h
  · rw [h]
    exact ps
  · rw [h,H.otherEnd_eq hp hq ne.symm]
    exact qs

/-- The colors after interchanging `a` and `b` on the copies inside `S`. -/
noncomputable def setSwitch (f : Coloring H C) (a b : C) (S : Finset W) (e : F) : C :=
  if (H.ends e).1 ∈ S then Equiv.swap a b (f e) else f e

theorem setSwitch_eq {f : Coloring H C} {a b : C} {S : Finset W} (closed : Closed f a b S)
    (e : F) (v : W) (hv : H.Incident v e) :
    setSwitch f a b S e = if v ∈ S then Equiv.swap a b (f e) else f e := by
  unfold setSwitch
  by_cases act : active f a b e
  · have same : v ∈ S ↔ (H.ends e).1 ∈ S := closed.incident_iff act hv (Or.inl rfl)
    by_cases vs : v ∈ S
    · rw [ite_eq_left vs,ite_eq_left (same.mp vs)]
    · rw [ite_eq_right vs,ite_eq_right (mt same.mpr vs)]
  · have no : f e ≠ a ∧ f e ≠ b := not_or.mp act
    have fixed : Equiv.swap a b (f e) = f e := Equiv.swap_apply_of_ne_of_ne no.1 no.2
    rw [fixed,ite_self,ite_self]

/-- "Interchange the colors on the paths ... Hence the switches preserve
properness" (TeX lines 2137–2140): interchanging two colors on the copies
inside a closed set of vertices gives a proper coloring. At a vertex of the
set every copy changes by the transposition of the two colors, and at every
other vertex nothing changes. -/
theorem switch_closed (f : Coloring H C) (a b : C) (S : Finset W) (closed : Closed f a b S) :
    ∃ g : Coloring H C, ∀ e v, H.Incident v e →
      g e = if v ∈ S then Equiv.swap a b (f e) else f e := by
  have proper : H.Proper (setSwitch f a b S) := by
    intro v e e' he he' same
    rw [setSwitch_eq closed e v he,setSwitch_eq closed e' v he'] at same
    by_cases vs : v ∈ S
    · rw [ite_eq_left vs,ite_eq_left vs] at same
      exact f.proper he he' ((Equiv.swap a b).injective same)
    · rw [ite_eq_right vs,ite_eq_right vs] at same
      exact f.proper he he' same
  exact ⟨⟨setSwitch f a b S,proper⟩,fun e v hv => setSwitch_eq closed e v hv⟩

section Switched

variable {f g : Coloring H C} {a b : C} {S : Finset W}
  (value : ∀ e v, H.Incident v e → g e = if v ∈ S then Equiv.swap a b (f e) else f e)
include value

/-- After a switch a vertex of the set is covered by a color exactly when
it was covered by the transposed color. -/
theorem switched_hit (v : W) (c : C) :
    hit g v c ↔ hit f v (if v ∈ S then Equiv.swap a b c else c) := by
  by_cases vs : v ∈ S
  · rw [ite_eq_left vs]
    constructor
    · rintro ⟨e,he,col⟩
      refine ⟨e,he,?_⟩
      rw [value e v he,ite_eq_left vs] at col
      rw [← col,Equiv.swap_apply_self]
    · rintro ⟨e,he,col⟩
      refine ⟨e,he,?_⟩
      rw [value e v he,ite_eq_left vs,col,Equiv.swap_apply_self]
  · rw [ite_eq_right vs]
    constructor
    · rintro ⟨e,he,col⟩
      refine ⟨e,he,?_⟩
      rw [value e v he,ite_eq_right vs] at col
      exact col
    · rintro ⟨e,he,col⟩
      refine ⟨e,he,?_⟩
      rw [value e v he,ite_eq_right vs]
      exact col

/-- A switch does not move the copies of a third color. -/
theorem switched_other {c : C} (ca : c ≠ a) (cb : c ≠ b) (e : F) : g e = c ↔ f e = c := by
  rw [value e (H.ends e).1 (Or.inl rfl)]
  by_cases vs : (H.ends e).1 ∈ S
  · rw [ite_eq_left vs]
    constructor
    · intro h
      have back := congrArg (Equiv.swap a b) h
      rw [Equiv.swap_apply_self,Equiv.swap_apply_of_ne_of_ne ca cb] at back
      exact back
    · intro h
      rw [h,Equiv.swap_apply_of_ne_of_ne ca cb]
  · rw [ite_eq_right vs]

/-- The coverage of a color changes exactly at the vertices of the switched
set at which exactly one of the two colors is present: "interchanging its
colors changes which of these two colors covers each end" (TeX lines
2150–2151). The count of the covered vertices with a property `P` therefore
changes parity with the number of such vertices with that property. -/
theorem switch_coverCount [Fintype W] (P : W → Prop) (c : C) :
    H.coverCount g c P % 2 = (H.coverCount f c P +
      if c = a ∨ c = b then
        (univ.filter fun v => P v ∧ v ∈ S ∧ ¬ (hit f v a ↔ hit f v b)).card else 0) % 2 := by
  have use := switched_hit value
  by_cases pair : c = a ∨ c = b
  · rw [ite_eq_left pair]
    unfold Multigraph.coverCount
    apply card_filter_toggle
    intro v _
    change (P v ∧ hit g v c) ↔
      ¬ ((P v ∧ hit f v c) ↔ (P v ∧ v ∈ S ∧ ¬ (hit f v a ↔ hit f v b)))
    rw [use v c]
    by_cases vs : v ∈ S
    · rw [ite_eq_left vs]
      rcases pair with ca | cb
      · rw [ca,Equiv.swap_apply_left]
        tauto
      · rw [cb,Equiv.swap_apply_right]
        tauto
    · rw [ite_eq_right vs]
      tauto
  · rw [ite_eq_right pair,Nat.add_zero]
    have no := not_or.mp pair
    have same (v : W) : hit g v c ↔ hit f v c := by
      rw [use v c]
      by_cases vs : v ∈ S
      · rw [ite_eq_left vs,Equiv.swap_apply_of_ne_of_ne no.1 no.2]
      · rw [ite_eq_right vs]
    unfold Multigraph.coverCount
    congr 2
    apply filter_congr
    intro v _
    exact and_congr_right fun _ => same v

end Switched

end Overfull.V64.Kempe
