import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-! The five-label calculation in Section 4 of v60. Number the vertices
cyclically along the red Hamilton cycle. Edge indices 0 through 4 are the red
cycle, and indices 5 through 9 are the blue cycle. -/

namespace Overfull.RepairFive

open Finset

abbrev Label := Fin 5
abbrev Edge := Fin 10

def red (e : Edge) : Bool := decide (e.val < 5)
def tail (e : Edge) : Label := ⟨e.val % 5, Nat.mod_lt _ (by decide)⟩
def head (e : Edge) : Label := tail e + (if red e then 1 else 2)

def touches (v : Label) (e : Edge) : Bool := tail e == v || head e == v

/-- Red or blue neighbor pair at an anchor. -/
def neighbors (i : Label) (color : Bool) (v : Label) : Bool :=
  if color then v == i+1 || v == i+4 else v == i+2 || v == i+3

/-- The four edges between the two neighbor pairs, not touching the anchor. -/
def fourCycle (i : Label) (e : Edge) : Bool :=
  !touches i e && (neighbors i true (tail e) != neighbors i true (head e))

def cut (s : Label → Bool) (e : Edge) : Bool := s (tail e) != s (head e)

/-- A block in the coarsened forbidden system at a label consists of its two
red incidences or its two blue incidences. -/
def part (v : Label) (color : Bool) (e : Edge) : Bool :=
  touches v e && (red e == color)

def mass (w : Edge → ℕ) (p : Edge → Bool) : ℕ := ∑ e, if p e then w e else 0

def residual (i : Label) (e : Edge) : ℕ := if fourCycle i e then 0 else 1

def cutSlack (w : Edge → ℕ) (s : Label → Bool) (v : Label) (color : Bool) : ℤ :=
  (mass w (cut s) : ℤ) - 2 * mass w (fun e => cut s e && part v color e)

/-- A cut or its complement isolates the specified pair of neighbors. -/
def isolates (i : Label) (color : Bool) (s : Label → Bool) : Bool :=
  (List.finRange 5).all (fun v => (s v != s i) == neighbors i color v)

private abbrev Mask := Bool × Bool × Bool × Bool × Bool

private def side (m : Mask) (v : Label) : Bool :=
  match v.val with
  | 0 => m.1
  | 1 => m.2.1
  | 2 => m.2.2.1
  | 3 => m.2.2.2.1
  | _ => m.2.2.2.2
private def code (s : Label → Bool) : Mask := (s 0,s 1,s 2,s 3,s 4)

private theorem side_code (s : Label → Bool) : side (code s) = s := by
  funext v
  fin_cases v <;> rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem residualTable : ∀ (i : Label) (m : Mask) (v : Label) (b : Bool),
    let z := cutSlack (residual i) (side m) v b
    if v == i && isolates i b (side m) then z = -2 else 0 ≤ z := by
  decide

/-- Exact finite cut classification after deleting the alternating four-cycle:
the deficit at a coarsened part is two on the indicated neighbor-pair cut,
and every other inequality holds, including the trivial cuts. -/
theorem residual_slack (i : Label) (s : Label → Bool) (v : Label) (b : Bool) :
    if v == i && isolates i b s then cutSlack (residual i) s v b = -2
    else 0 ≤ cutSlack (residual i) s v b := by
  simpa only [side_code] using residualTable i (code s) v b

private theorem summed_mass (w : Edge → ℕ) (p : Label → Edge → Bool) :
    (∑ i, mass w (p i)) = ∑ e, (∑ i, if p i e then (1 : ℕ) else 0) * w e := by
  unfold mass
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  cases p i e <;> simp

private theorem four_appearances : ∀ e : Edge,
    (∑ i : Label, if fourCycle i e then (1 : ℕ) else 0) = 2 := by decide

private theorem part_appearances : ∀ (b : Bool) (e : Edge),
    (∑ i : Label, if part i b e then (1 : ℕ) else 0) = (if red e = b then 2 else 0) := by
  decide

/-- The five four-cycles contain every parallel class twice. -/
theorem four_cycle_sum (w : Edge → ℕ) : ∑ i, mass w (fourCycle i) = 2 * ∑ e, w e := by
  rw [summed_mass, mul_sum]
  simp only [four_appearances]

private theorem part_sum (w : Edge → ℕ) (b : Bool) :
    (∑ i, mass w (fun e => part i b e)) = 2 * ∑ e, if red e = b then w e else 0 := by
  rw [summed_mass, mul_sum]
  apply sum_congr rfl
  intro e _
  simp only [part_appearances]
  by_cases h : red e = b <;> simp [h]

/-- Equal red and blue degree at every vertex implies that the sum of the red
degrees is the total weight of all ten classes. -/
theorem balanced_part_sum (w : Edge → ℕ)
    (balanced : ∀ i, mass w (part i true) = mass w (part i false)) :
    (∑ i, mass w (part i true)) = ∑ e, w e := by
  have eq : (∑ i, mass w (part i true)) = ∑ i, mass w (part i false) :=
    sum_congr rfl (fun i _ => balanced i)
  have both : (∑ e, if red e = true then w e else 0) +
      (∑ e, if red e = false then w e else 0) = ∑ e, w e := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    cases red e <;> simp
  rw [part_sum w true, part_sum w false] at eq
  rw [part_sum w true]
  omega

/-- Once the five alternating four-cycle deletion tests force slack two,
the positive integer multiplicity of each class is exactly one. -/
theorem multiplicity_one (w : Edge → ℕ) (positive : ∀ e, 0 < w e)
    (balanced : ∀ i, mass w (part i true) = mass w (part i false))
    (tight : ∀ i, mass w (fourCycle i) = mass w (part i true) + 2) :
    ∀ e, w e = 1 := by
  have total : (∑ i, mass w (fourCycle i)) = ∑ i, (mass w (part i true) + 2) :=
    sum_congr rfl (fun i _ => tight i)
  rw [four_cycle_sum, sum_add_distrib, balanced_part_sum w balanced] at total
  simp at total
  have sumTen : (∑ e, w e) = 10 := by omega
  intro e
  by_contra wrong
  have lt : (∑ _ : Edge, (1 : ℕ)) < ∑ x, w x :=
    sum_lt_sum (fun x _ => positive x) ⟨e, mem_univ _, by have := positive e; omega⟩
  simp [sumTen] at lt

/-- The allowed cuts at which the residual figure-eight can be deficient
are precisely the cuts separating either neighbor pair from the remaining
three labels. A triangle or digon admits an anchor outside its vertex set,
and a longer circuit can use its given fresh anchor. -/
private def meets (vertices : Label → Bool) (group : Label → Bool) : Bool :=
  (List.finRange 5).any (fun v => vertices v && group v)
private def size (vertices : Label → Bool) : ℕ :=
  ((List.finRange 5).filter vertices).length

set_option maxHeartbeats 1000000 in
private theorem anchorTable : ∀ m : Mask,
    (size (side m) = 2 ∨ size (side m) = 3 →
      ∃ i, side m i = false ∧ meets (side m) (neighbors i true) ∧
        meets (side m) (neighbors i false)) ∧
    (∀ i, 4 ≤ size (side m) → side m i = true →
      meets (side m) (neighbors i true) ∧ meets (side m) (neighbors i false)) := by
  decide

theorem short_anchor (vertices : Label → Bool)
    (h : size vertices = 2 ∨ size vertices = 3) :
    ∃ i, vertices i = false ∧ meets vertices (neighbors i true) ∧
      meets vertices (neighbors i false) := by
  simpa only [side_code] using (anchorTable (code vertices)).1 (by simpa only [side_code] using h)

theorem long_anchor (vertices : Label → Bool) (i : Label)
    (h : 4 ≤ size vertices) (visits : vertices i = true) :
    meets vertices (neighbors i true) ∧ meets vertices (neighbors i false) := by
  simpa only [side_code] using (anchorTable (code vertices)).2 i
    (by simpa only [side_code] using h) (by simpa only [side_code] using visits)

end Overfull.RepairFive
