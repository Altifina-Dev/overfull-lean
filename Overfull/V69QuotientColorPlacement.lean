import Overfull.V69QuotientColorEnlargement
import Mathlib.Data.Finset.Sort

/-! Move the vertices occupying bad positions into distinct good empty
positions. The order is used only to choose the destinations deterministically. -/

namespace Overfull.V69.QuotientColor

open Finset

variable {U : Type*} [Fintype U] [LinearOrder U] {s : ℕ}

def toMove (pos : U → Fin s) (bad : Finset (Fin s)) : Finset U :=
  univ.filter fun u => pos u ∈ bad

def destinations (pos : U → Fin s) (bad : Finset (Fin s)) : Finset (Fin s) :=
  ((univ.image pos) ∪ bad)ᶜ

omit [LinearOrder U] in
private theorem mem_move (pos : U → Fin s) (bad : Finset (Fin s)) (u : U) :
    u ∈ toMove pos bad ↔ pos u ∈ bad := by simp [toMove]

omit [LinearOrder U] in
private theorem mem_dest (pos : U → Fin s) (bad : Finset (Fin s)) (i : Fin s) :
    i ∈ destinations pos bad ↔ i ∉ univ.image pos ∧ i ∉ bad := by simp [destinations]

omit [LinearOrder U] in
theorem move_fits (pos : U → Fin s) (inj : Function.Injective pos) (bad : Finset (Fin s))
    (space : Fintype.card U+bad.card ≤ s) : (toMove pos bad).card ≤ (destinations pos bad).card := by
  let B := univ.image pos
  have bi : (toMove pos bad).image pos = B ∩ bad := by
    ext i
    simp only [mem_image,mem_inter,B,mem_univ,true_and,mem_move]
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,rfl⟩,hu⟩
    · rintro ⟨⟨u,rfl⟩,hu⟩
      exact ⟨u,hu,rfl⟩
  have m : (toMove pos bad).card = (B ∩ bad).card :=
    (card_image_of_injective _ inj).symm.trans (congrArg card bi)
  have size : B.card = Fintype.card U := (card_image_of_injective _ inj).trans card_univ
  have both := card_union_add_card_inter B bad
  have total := card_compl_add_card (B ∪ bad)
  change (destinations pos bad).card+(B ∪ bad).card = Fintype.card (Fin s) at total
  rw [Fintype.card_fin] at total
  omega

def rankInto {α β : Type*} [LinearOrder α] [LinearOrder β] (A : Finset α) (B : Finset β)
    (fit : A.card ≤ B.card) (a : A) : B :=
  B.orderIsoOfFin rfl (Fin.castLE fit ((A.orderIsoOfFin rfl).symm a))

private theorem rank_injective {α β : Type*} [LinearOrder α] [LinearOrder β] (A : Finset α) (B : Finset β)
    (fit : A.card ≤ B.card) : Function.Injective (rankInto A B fit) := by
  intro a b eq
  apply (A.orderIsoOfFin rfl).symm.injective
  apply Fin.ext
  exact congrArg (fun j : Fin B.card => j.val) ((B.orderIsoOfFin rfl).injective eq)

def relocate (pos : U → Fin s) (bad : Finset (Fin s)) (u : U) : Fin s :=
  if f : (toMove pos bad).card ≤ (destinations pos bad).card then
    if h : u ∈ toMove pos bad then (rankInto _ _ f ⟨u,h⟩).val else pos u
  else pos u

theorem relocate_stays (pos : U → Fin s) (bad : Finset (Fin s)) (u : U) (good : u ∉ toMove pos bad) :
    relocate pos bad u = pos u := by simp [relocate,good]

theorem relocate_good (pos : U → Fin s) (bad : Finset (Fin s))
    (fit : (toMove pos bad).card ≤ (destinations pos bad).card) (u : U) : relocate pos bad u ∉ bad := by
  by_cases hu : u ∈ toMove pos bad
  · simp only [relocate,dite_eq_left fit,dite_eq_left hu]
    exact ((mem_dest pos bad _).mp (rankInto _ _ fit ⟨u,hu⟩).property).2
  · rw [relocate_stays pos bad u hu]
    exact fun h => hu ((mem_move pos bad u).mpr h)

theorem relocate_injective (pos : U → Fin s) (inj : Function.Injective pos) (bad : Finset (Fin s)) :
    Function.Injective (relocate pos bad) := by
  intro u v eq
  by_cases f : (toMove pos bad).card ≤ (destinations pos bad).card
  · by_cases hu : u ∈ toMove pos bad <;> by_cases hv : v ∈ toMove pos bad
    · simp [relocate,f,hu,hv] at eq
      exact congrArg Subtype.val (rank_injective _ _ f eq)
    · have h := (mem_dest pos bad _).mp (rankInto _ _ f ⟨u,hu⟩).property
      simp only [relocate,dite_eq_left f,dite_eq_left hu,dite_eq_right hv] at eq
      exact (h.1 (eq ▸ mem_image_of_mem pos (mem_univ v))).elim
    · have h := (mem_dest pos bad _).mp (rankInto _ _ f ⟨v,hv⟩).property
      simp only [relocate,dite_eq_left f,dite_eq_right hu,dite_eq_left hv] at eq
      exact (h.1 (eq ▸ mem_image_of_mem pos (mem_univ u))).elim
    · exact inj (by simpa [relocate,f,hu,hv] using eq)
  · exact inj (by simpa [relocate,f] using eq)

end Overfull.V69.QuotientColor
