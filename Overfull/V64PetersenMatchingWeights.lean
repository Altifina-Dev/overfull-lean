import Overfull.V64StructurePetersen
import Overfull.V64VertexDeletion
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Section 9. The six Petersen perfect matchings identify the fifteen support
edges with pairs of matching indices. The weights on six odd cuts recover
the coefficients of a regular weighting. -/

namespace Overfull.V64

/-- Deleting any one vertex preserves the obstruction to a degree-coloring. -/
theorem PetersenObstruction.not_colorable_vertexDeletion {E : Type*} [Fintype E] {D : ℕ}
    {R : Multigraph PetersenVertex E} (h : PetersenObstruction R D)
    (z : PetersenVertex) : ¬ (R.vertexDeletion z).Colorable D := by
  intro colored
  apply h.not_colorable
  apply R.colorable_of_vertexDeletion z h.2.1 _ colored
  change Even (Fintype.card (Bool × Fin 5))
  exact ⟨5, by decide⟩

namespace PetersenWeights

abbrev Slot := Fin 15
abbrev Row := Fin 6

/-- Slots 0–4 are the outer edges, 5–9 the inner edges, and 10–14 the spokes. -/
def ends : Slot → PetersenVertex × PetersenVertex :=
  ![((false, 0), (false, 1)),
    ((false, 1), (false, 2)),
    ((false, 2), (false, 3)),
    ((false, 3), (false, 4)),
    ((false, 4), (false, 0)),
    ((true, 0), (true, 2)),
    ((true, 1), (true, 3)),
    ((true, 2), (true, 4)),
    ((true, 3), (true, 0)),
    ((true, 4), (true, 1)),
    ((false, 0), (true, 0)),
    ((false, 1), (true, 1)),
    ((false, 2), (true, 2)),
    ((false, 3), (true, 3)),
    ((false, 4), (true, 4))]

/-- Row 5 is the matching of all spokes. Row j < 5 has just the spoke at j. -/
def rows : Slot → Row × Row :=
  ![(4,2), (0,3), (1,4), (2,0), (3,1), (4,3), (0,4), (1,0), (2,1), (3,2), (0,5), (1,5), (2,5), (3,5), (4,5)]

/-- The selected support edges are exactly the five edges of the given row. -/
def rowWeight (w : Slot → ℕ) : Row → ℕ :=
  ![w 1 + w 3 + w 6 + w 7 + w 10,
    w 2 + w 4 + w 7 + w 8 + w 11,
    w 0 + w 3 + w 8 + w 9 + w 12,
    w 1 + w 4 + w 5 + w 9 + w 13,
    w 0 + w 2 + w 5 + w 6 + w 14,
    w 10 + w 11 + w 12 + w 13 + w 14]

/-- The sum of the three bundle multiplicities at a vertex. -/
def vertexWeight (w : Slot → ℕ) (v : PetersenVertex) : ℕ :=
  if v.1 then ![w 5 + w 8 + w 10,
    w 6 + w 9 + w 11,
    w 5 + w 7 + w 12,
    w 6 + w 8 + w 13,
    w 7 + w 9 + w 14] v.2
  else ![w 0 + w 4 + w 10,
    w 0 + w 1 + w 11,
    w 1 + w 2 + w 12,
    w 2 + w 3 + w 13,
    w 3 + w 4 + w 14] v.2

/-- The two row indices at every edge are distinct and every unordered
pair occurs, exactly once. -/
theorem rows_of_edges :
    (∀ e, (rows e).1 ≠ (rows e).2) ∧
    ∀ i j : Row, i ≠ j → ∃! e : Slot, rows e = (i,j) ∨ rows e = (j,i) := by
  unfold ExistsUnique
  decide +kernel

/-- Summing the two row weights at an edge gives four times the edge's
multiplicity plus twice the common degree. -/
theorem edge_weight_identity {w : Slot → ℕ} {D : ℕ}
    (reg : ∀ v, vertexWeight w v = D) (e : Slot) :
    4 * w e + 2 * D = rowWeight w (rows e).1 + rowWeight w (rows e).2 := by
  have h0 : w 0 + w 4 + w 10 = D := reg (false, 0)
  have h1 : w 0 + w 1 + w 11 = D := reg (false, 1)
  have h2 : w 1 + w 2 + w 12 = D := reg (false, 2)
  have h3 : w 2 + w 3 + w 13 = D := reg (false, 3)
  have h4 : w 3 + w 4 + w 14 = D := reg (false, 4)
  have h5 : w 5 + w 8 + w 10 = D := reg (true, 0)
  have h6 : w 6 + w 9 + w 11 = D := reg (true, 1)
  have h7 : w 5 + w 7 + w 12 = D := reg (true, 2)
  have h8 : w 6 + w 8 + w 13 = D := reg (true, 3)
  have h9 : w 7 + w 9 + w 14 = D := reg (true, 4)
  fin_cases e <;> simp [rows, rowWeight] <;> omega

/-- The only possible common residual weight after removing integral
copies of the six perfect matchings is zero or one simple Petersen graph.
The six lower bounds are the odd-cut inequalities on the matching cuts. -/
theorem coefficients {w : Slot → ℕ} {D : ℕ}
    (reg : ∀ v, vertexWeight w v = D) (cut : ∀ j, D ≤ rowWeight w j) :
    ∃ (base : ℕ) (coefficient : Row → ℕ), base ≤ 1 ∧
      D = 3 * base + ∑ j, coefficient j ∧
      ∀ e, w e = base + coefficient (rows e).1 + coefficient (rows e).2 := by
  let numer (j : Row) := rowWeight w j - D
  have recover (e : Slot) : 4 * w e = numer (rows e).1 + numer (rows e).2 := by
    have := edge_weight_identity reg e
    have := cut (rows e).1
    have := cut (rows e).2
    dsimp [numer]
    omega
  have pair (i j : Row) (distinct : i ≠ j) : (numer i + numer j) % 4 = 0 := by
    obtain ⟨e, choice, _⟩ := rows_of_edges.2 i j distinct
    have info := recover e
    rcases choice with h | h <;> rw [h] at info <;> dsimp only at info <;> omega
  have modZero : numer 0 % 4 = 0 ∨ numer 0 % 4 = 2 := by
    have := pair 0 1 (by decide)
    have := pair 0 2 (by decide)
    have := pair 1 2 (by decide)
    omega
  have same (i : Row) : numer i % 4 = numer 0 % 4 := by
    by_cases h : i = 0
    · simp [h]
    · have := pair i 0 h
      omega
  let base := numer 0 % 4 / 2
  let coefficient (j : Row) := numer j / 4
  have representation (e : Slot) :
      w e = base + coefficient (rows e).1 + coefficient (rows e).2 := by
    have := same (rows e).1
    have := same (rows e).2
    have := recover e
    dsimp [base, coefficient]
    omega
  refine ⟨base, coefficient, by dsimp [base]; omega, ?_, representation⟩
  have atZero : w 0 + w 4 + w 10 = D := reg (false,0)
  rw [representation 0, representation 4, representation 10] at atZero
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero]
  change base + coefficient 4 + coefficient 2 + (base + coefficient 3 + coefficient 1) +
    (base + coefficient 0 + coefficient 5) = D at atZero
  change D = 3 * base + (coefficient 0 + (coefficient 1 + (coefficient 2 +
    (coefficient 3 + (coefficient 4 + coefficient 5)))))
  omega

end PetersenWeights
end Overfull.V64
