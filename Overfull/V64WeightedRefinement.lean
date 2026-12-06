import Overfull.Refinement
import Overfull.V64Multigraph

/-! The symmetric refinement estimate in the weighted double cover in
Lemma 3.1. We use integer weights (edge multiplicities). Dividing by r
recovers the manuscript's normalized weights. -/

namespace Overfull.V64.WeightedRefinement

open Finset Overfull.Refinement
open scoped Classical

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

/-- Count ordered pairs with multiplicity inside the current cells. -/
def internalWeight (w : V × V → ℕ) (cell : V → I) : ℕ :=
  ∑ p, if cell p.1 = cell p.2 then w p else 0

def cutWeight (w : V × V → ℕ) (cell : V → I) (side : V → Bool) : ℕ :=
  ∑ p, if cell p.1 = cell p.2 ∧ side p.1 ≠ side p.2 then w p else 0

/-- Refining each cell by a shore and its sheet image loses at most twice
the original ordered cut weight, even for cells fixed by the sheet swap. -/
theorem symmetric_refinement (w : V × V → ℕ) (cell : V → I) (σ : V ≃ V) (S : Finset V)
    (stable : Stable cell σ) (preserves : ∀ x y, w (σ x, σ y) = w (x,y)) :
    internalWeight w cell ≤ internalWeight w (refine cell σ S) +
      2 * cutWeight w cell (bit S) := by
  let cut (p : V × V) := if cell p.1 = cell p.2 ∧ bit S p.1 ≠ bit S p.2 then w p else 0
  let flip := σ.prodCongr σ
  have bound (p : V × V) :
      (if cell p.1 = cell p.2 then w p else 0) ≤
      (if refine cell σ S p.1 = refine cell σ S p.2 then w p else 0) +
        cut p + cut (flip p) := by
    rcases p with ⟨x,y⟩
    change (if cell x = cell y then w (x,y) else 0) ≤
      (if refine cell σ S x = refine cell σ S y then w (x,y) else 0) +
      cut (x,y) + cut (σ x,σ y)
    by_cases same : cell x = cell y
    · have image := (stable x y).mp same
      by_cases a : bit S x = bit S y <;> by_cases b : bit S (σ x) = bit S (σ y) <;>
        simp [refine, cut, same, image, a, b, preserves]
    · simp [same]
  have sumBound := sum_le_sum (s := univ) (fun p _ => bound p)
  rw [sum_add_distrib, sum_add_distrib, flip.sum_comp cut] at sumBound
  change internalWeight w cell ≤ internalWeight w (refine cell σ S) +
    cutWeight w cell (bit S) + cutWeight w cell (bit S) at sumBound
  omega

variable {E : Type*}

/-- Numerator of the normalized weight of an ordered pair of sheet vertices. -/
noncomputable def sheetWeight [Fintype E] (G : Multigraph V E) (p : (V × Bool) × (V × Bool)) :
    ℕ := if p.1.2 = p.2.2 then 0 else G.multiplicity p.1.1 p.2.1

def exchange : (V × Bool) ≃ (V × Bool) where
  toFun x := (x.1, !x.2)
  invFun x := (x.1, !x.2)
  left_inv := by rintro ⟨v,b⟩; cases b <;> rfl
  right_inv := by rintro ⟨v,b⟩; cases b <;> rfl

theorem sheet_refinement [Fintype E] (G : Multigraph V E) (cell : V × Bool → I)
    (S : Finset (V × Bool)) (stable : Stable cell exchange) :
    internalWeight (sheetWeight G) cell ≤ internalWeight (sheetWeight G) (refine cell exchange S) +
      2 * cutWeight (sheetWeight G) cell (bit S) := by
  apply symmetric_refinement _ _ _ _ stable
  rintro ⟨u,b⟩ ⟨v,c⟩
  cases b <;> cases c <;> rfl

end Overfull.V64.WeightedRefinement
