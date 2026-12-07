import Overfull.V64ApplicationsScaling
import Overfull.V64Obstructions

/-! The matching-decomposition step in the manuscript proof of Theorem 12.3.
The input is precisely the part of Corollary 11.6(1) and Proposition 11.7(2)
used there: a partition into Δ−3 matchings and a remainder with a six-matching
double cover. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype E] (G : Multigraph V E)

/-- The proper coloring of the complement partitions it into Δ−3 matchings. -/
def HasMatchingPacking (d : ℕ) : Prop :=
  ∃ R : Finset E, (G.onEdges Rᶜ).Colorable (d-3) ∧ (G.onEdges R).MatchingCover 2 6

theorem HasMatchingPacking.double_cover {d : ℕ} (h : G.HasMatchingPacking d) (hd : 3 ≤ d) :
    G.MatchingCover 2 (2*d) := by
  obtain ⟨R,outside,inside⟩ := h
  obtain ⟨c,hc⟩ := (G.onEdges Rᶜ).colorable_parallelCopies 2 outside
  obtain ⟨b,hb⟩ := (G.onEdges R).matchingCover_iff_parallelCopies_colorable.mp inside
  let I := Fin (2*(d-3)) ⊕ Fin 6
  let palette : I ≃ Fin (2*d) := Fintype.equivFinOfCardEq (by simp [I]; omega)
  let paint (e : E × Fin 2) : I := if h : e.1 ∈ R then
    .inr (b (⟨e.1,h⟩,e.2)) else .inl (c (⟨e.1,mem_compl.mpr h⟩,e.2))
  apply G.matchingCover_iff_parallelCopies_colorable.mpr
  refine ⟨fun e => palette (paint e),?_⟩
  rintro v ⟨e,i⟩ ⟨f,j⟩ he hf same
  have eq := palette.injective same
  by_cases er : e ∈ R <;> by_cases fr : f ∈ R
  · have eq' := Sum.inr.inj (by simpa only [paint,dite_eq_left er,dite_eq_left fr] using eq :
        (Sum.inr (b (⟨e,er⟩,i)) : I) = Sum.inr (b (⟨f,fr⟩,j)))
    have equal := @hb v (⟨e,er⟩,i) (⟨f,fr⟩,j) he hf eq'
    exact congrArg (fun x : R × Fin 2 => (x.1.val,x.2)) equal
  · simp [paint,er,fr] at eq
  · simp [paint,er,fr] at eq
  · have eq' := Sum.inl.inj (by simpa only [paint,dite_eq_right er,dite_eq_right fr] using eq :
        (Sum.inl (c (⟨e,mem_compl.mpr er⟩,i)) : I) = Sum.inl (c (⟨f,mem_compl.mpr fr⟩,j)))
    have equal := @hc v (⟨e,mem_compl.mpr er⟩,i) (⟨f,mem_compl.mpr fr⟩,j) he hf eq'
    exact congrArg (fun x : (Rᶜ : Finset E) × Fin 2 => (x.1.val,x.2)) equal

end Overfull.V64.Multigraph
