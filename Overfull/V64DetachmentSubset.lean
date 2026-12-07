import Overfull.V64IncidenceClasses

/-! One detachment step of Lemma 7.2 for the incidences that are still at
the unfinished vertex. The selection of `select_class_counts` is applied to
the remaining set, and all counts are read in the full set of incidences. -/

namespace Overfull.V64.Detachment

open Finset
open scoped Classical

variable {I G L P T N : Type*}

/-- The classes of the incidences in a set `R`. -/
def Classes.restrict (q : Classes I G L P T N) (R : Finset I) : Classes R G L P T N where
  groupOf := q.groupOf
  labelOf := fun i => q.labelOf i.val
  bundleOf := fun i => q.bundleOf i.val
  kindOf := q.kindOf
  neighborOf := q.neighborOf

variable [Fintype I] [DecidableEq I]

private theorem map_filter_sub (R : Finset I) (p : I → Prop) {d₁ : DecidablePred p}
    {d₂ : DecidablePred fun i : R => p i.val} :
    (univ.filter fun i : R => p i.val).map (Function.Embedding.subtype _) =
      univ.filter p ∩ R := by
  ext x
  rw [mem_map,mem_inter,mem_filter]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨⟨mem_univ _,(mem_filter.mp hj).2⟩,j.property⟩
  · rintro ⟨⟨_,h1⟩,h2⟩
    exact ⟨⟨x,h2⟩,mem_filter.mpr ⟨mem_univ _,h1⟩,rfl⟩

variable [DecidableEq G] [DecidableEq L] [DecidableEq P] [DecidableEq T] [DecidableEq N]

/-- Each class either misses `R` or is, inside `R`, a class of the
restricted system. -/
private theorem restricted_class (q : Classes I G L P T N) (R : Finset I)
    (a : Arc I G L P T N) :
    occupants q a ∩ R = ∅ ∨ ∃ a' : Arc R G L P T N,
      (occupants (q.restrict R) a').map (Function.Embedding.subtype _) = occupants q a ∩ R := by
  rcases a with g|l|i|p|t|n|u
  · exact Or.inr ⟨groupArc g,map_filter_sub R fun i => q.groupOf (q.labelOf i) = g⟩
  · exact Or.inr ⟨labelArc l,map_filter_sub R fun i => q.labelOf i = l⟩
  · by_cases hi : i ∈ R
    · refine Or.inr ⟨itemArc ⟨i,hi⟩,?_⟩
      change ({⟨i,hi⟩} : Finset R).map (Function.Embedding.subtype _) = {i} ∩ R
      ext x
      rw [mem_map,mem_inter,mem_singleton]
      constructor
      · rintro ⟨j,hj,rfl⟩
        rw [mem_singleton.mp hj]
        exact ⟨rfl,hi⟩
      · rintro ⟨rfl,_⟩
        exact ⟨⟨x,hi⟩,mem_singleton_self _,rfl⟩
    · left
      change ({i} : Finset I) ∩ R = ∅
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨h1,h2⟩ := mem_inter.mp hx
      rw [mem_singleton.mp h1] at h2
      exact hi h2
  · exact Or.inr ⟨bundleArc p,map_filter_sub R fun i => q.bundleOf i = p⟩
  · exact Or.inr ⟨kindArc t,map_filter_sub R fun i => q.kindOf (q.bundleOf i) = t⟩
  · exact Or.inr ⟨neighborArc n,
      map_filter_sub R fun i => q.neighborOf (q.kindOf (q.bundleOf i)) = n⟩
  · refine Or.inr ⟨returnArc u,?_⟩
    change (univ : Finset R).map (Function.Embedding.subtype _) = univ ∩ R
    ext x
    rw [mem_map,mem_inter]
    constructor
    · rintro ⟨j,_,rfl⟩
      exact ⟨mem_univ _,j.property⟩
    · rintro ⟨_,h⟩
      exact ⟨⟨x,h⟩,mem_univ _,rfl⟩

private theorem mem_inter_of {α : Type*} {d : DecidableEq α} {a : α} {s t : Finset α} :
    a ∈ @Inter.inter (Finset α) (@Finset.instInter α d) s t ↔ a ∈ s ∧ a ∈ t :=
  Finset.mem_inter

variable [Fintype G] [Fintype L] [Fintype P] [Fintype T] [Fintype N]

/-- One step of the detachment for the remaining incidences `R`: a set
`S ⊆ R` whose intersection with every class rounds the number of remaining
incidences of that class divided by `k`. -/
theorem select_on (q : Classes I G L P T N) (R : Finset I) (k : ℕ) (hk : 0 < k) :
    ∃ S : Finset I, S ⊆ R ∧ ∀ a : Arc I G L P T N,
      Rounds (((occupants q a ∩ R).card : ℝ)/k) (occupants q a ∩ S).card := by
  obtain ⟨S',hS'⟩ := select_class_counts (q.restrict R) k hk
  have sub : S'.map (Function.Embedding.subtype _) ⊆ R := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hx
    exact j.property
  refine ⟨S'.map (Function.Embedding.subtype _),sub,?_⟩
  intro a
  rcases restricted_class q R a with empty | ⟨a',ha'⟩
  · have none : occupants q a ∩ S'.map (Function.Embedding.subtype _) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨h1,h2⟩ := mem_inter.mp hx
      exact (eq_empty_iff_forall_notMem.mp empty) x (mem_inter.mpr ⟨h1,sub h2⟩)
    rw [empty,none]
    simp [Rounds]
  · have h := hS' a'
    have c1 : (occupants q a ∩ R).card = (occupants (q.restrict R) a').card := by
      rw [← ha',card_map]
    rw [c1]
    convert h using 2
    symm
    apply card_bij (fun (j : R) _ => j.val)
    · intro j hj
      obtain ⟨h1,h2⟩ := mem_inter_of.mp hj
      have inClass : j.val ∈ occupants q a ∩ R := by
        rw [← ha']
        exact mem_map.mpr ⟨j,h1,rfl⟩
      exact mem_inter.mpr ⟨(mem_inter.mp inClass).1,mem_map.mpr ⟨j,h2,rfl⟩⟩
    · intro j _ j' _ eq
      exact Subtype.ext eq
    · intro x hx
      obtain ⟨h1,h2⟩ := mem_inter.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_map.mp h2
      have inClass : j.val ∈ occupants q a ∩ R := mem_inter.mpr ⟨h1,j.property⟩
      rw [← ha'] at inClass
      obtain ⟨j',hj',eq⟩ := mem_map.mp inClass
      have same : j' = j := Subtype.ext eq
      rw [same] at hj'
      exact ⟨j,mem_inter_of.mpr ⟨hj',hj⟩,rfl⟩

end Overfull.V64.Detachment
