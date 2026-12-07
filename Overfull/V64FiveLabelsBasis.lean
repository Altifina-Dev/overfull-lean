import Overfull.FiveWeights
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The linear algebra of the step "The simple remainder" in the proof of
Lemma 4.3 (lines 1957–1970 of the TeX), for the ten classes in pentagon
order: the incidence vectors of the five alternating four-cycles `C_i` form
a basis of the edge weights on `K_5` with equal red and blue degree at every
label. The five degree equations are independent, so the solution space has
dimension `10 - 5 = 5`, and the five vectors are independent. Rational
weights are used; the multiplicities are natural numbers. -/

namespace Overfull.V64.FiveLabels

open Finset
open RepairFive

/-- Each support edge lies in exactly two of the four-cycles `C_i`. This is
the first of them. -/
def cycA (e : Edge) : Label := tail e + 4

/-- The second four-cycle through a support edge. -/
def cycB (e : Edge) : Label := tail e + (if red e then 2 else 3)

/-- Each support edge lies in exactly two of the `C_i` (line 1966). -/
theorem fourCycle_eq : ∀ (i : Label) (e : Edge),
    fourCycle i e = (decide (cycA e = i) || decide (cycB e = i)) := by decide

theorem cycA_ne_cycB : ∀ e : Edge, cycA e ≠ cycB e := by decide

/-- Each pair of the four-cycles shares an edge (line 1967). -/
theorem shared_edge : ∀ i j : Label, i ≠ j →
    ∃ e : Edge, (cycA e = i ∧ cycB e = j) ∨ (cycA e = j ∧ cycB e = i) := by decide

/-- The coefficient of the class `e` in the degree equation at the label
`i`, "red degree minus blue degree": `1` for a red class at `i`, `-1` for a
blue class at `i`, and `0` for a class not at `i`. -/
def degreeSign (i : Label) (e : Edge) : ℤ :=
  if touches i e then (if red e then 1 else -1) else 0

/-- The matrix of the five degree equations. -/
def degreeMatrix : Matrix Label Edge ℚ := fun i e => (degreeSign i e : ℚ)

/-- The incidence vector of the alternating four-cycle `C_i`. -/
def cycleVec (i : Label) : Edge → ℚ := fun e => if fourCycle i e then 1 else 0

private theorem sign_table : ∀ (i : Label) (e : Edge), degreeSign i e =
    (if red e then 1 else -1) *
      ((if tail e = i then 1 else 0) + (if head e = i then 1 else 0)) := by decide

private theorem pair_table : ∀ u v : Label, u ≠ v →
    ∃ e : Edge, (tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u) := by decide

private theorem kernel_table : ∀ i j : Label,
    ∑ e : Edge, degreeSign j e * (if fourCycle i e then 1 else 0) = 0 := by decide

theorem degreeMatrix_apply (w : Edge → ℚ) (i : Label) :
    degreeMatrix.mulVecLin w i = ∑ e, (degreeSign i e : ℚ) * w e := rfl

private theorem sum_degreeSign (γ : Label → ℚ) (e : Edge) :
    ∑ i, γ i * (degreeSign i e : ℚ) =
      (if red e then 1 else -1) * (γ (tail e) + γ (head e)) := by
  have term : ∀ i : Label, γ i * (degreeSign i e : ℚ) = (if red e then 1 else -1) *
      ((if tail e = i then γ i else 0) + (if head e = i then γ i else 0)) := by
    intro i
    rw [sign_table]
    push_cast
    split_ifs <;> ring
  simp only [term, ← mul_sum, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]

/-- Lines 1959–1964. The five degree equations are independent: a linear
relation with coefficients `γ_i` gives `γ_u + γ_v = 0` on every support edge,
the relations on a triangle force its three coefficients to vanish, and the
remaining coefficients then vanish too. -/
theorem degree_equations_independent : LinearIndependent ℚ degreeMatrix.row := by
  rw [Fintype.linearIndependent_iff]
  intro γ h
  have at_edge (e : Edge) : γ (tail e) + γ (head e) = 0 := by
    have he := congrFun h e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply,
      degreeMatrix] at he
    rw [sum_degreeSign] at he
    cases hr : red e <;> simp [hr] at he <;> linarith
  have pair (u v : Label) (ne : u ≠ v) : γ u + γ v = 0 := by
    obtain ⟨e, ⟨t, hd⟩ | ⟨t, hd⟩⟩ := pair_table u v ne
    · rw [← t, ← hd]; exact at_edge e
    · rw [← t, ← hd, add_comm]; exact at_edge e
  have h01 := pair 0 1 (by decide)
  have h02 := pair 0 2 (by decide)
  have h12 := pair 1 2 (by decide)
  have zero : γ 0 = 0 := by linarith
  intro i
  by_cases hi : i = 0
  · rw [hi]; exact zero
  · have := pair 0 i (Ne.symm hi)
    linarith

/-- The value of a combination of the five incidence vectors on a class is
the sum of the two coefficients of the four-cycles through it: the pair sum
`a_i + a_j` (lines 1966–1968 and 1982). -/
theorem sum_cycleVec (a : Label → ℚ) (e : Edge) :
    ∑ i, a i * cycleVec i e = a (cycA e) + a (cycB e) := by
  have term : ∀ i : Label, a i * cycleVec i e =
      (if cycA e = i then a i else 0) + (if cycB e = i then a i else 0) := by
    intro i
    have ne := cycA_ne_cycB e
    unfold cycleVec
    rw [fourCycle_eq]
    by_cases x : cycA e = i
    · have y : ¬cycB e = i := fun y => ne (x.trans y.symm)
      simp [x, y]
    · by_cases y : cycB e = i <;> simp [x, y]
  simp only [term, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]

/-- Lines 1966–1970. A zero linear combination of the five incidence vectors
with coefficients `a_i` gives `a_i + a_j = 0` for all distinct `i`, `j`, so
the five vectors are independent. -/
theorem cycle_vectors_independent : LinearIndependent ℚ cycleVec := by
  rw [Fintype.linearIndependent_iff]
  intro a h
  have at_edge (e : Edge) : a (cycA e) + a (cycB e) = 0 := by
    have he := congrFun h e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
    rw [sum_cycleVec] at he
    exact he
  have pair (i j : Label) (ne : i ≠ j) : a i + a j = 0 := by
    obtain ⟨e, h | h⟩ := shared_edge i j ne
    · have := at_edge e
      rwa [h.1, h.2] at this
    · have := at_edge e
      rw [h.1, h.2] at this
      linarith
  have h01 := pair 0 1 (by decide)
  have h02 := pair 0 2 (by decide)
  have h12 := pair 1 2 (by decide)
  have zero : a 0 = 0 := by linarith
  intro i
  by_cases hi : i = 0
  · rw [hi]; exact zero
  · have := pair 0 i (Ne.symm hi)
    linarith

/-- Each alternating four-cycle has equal red and blue degree at every
label. -/
theorem cycleVec_balanced (i : Label) : degreeMatrix.mulVecLin (cycleVec i) = 0 := by
  funext j
  rw [degreeMatrix_apply]
  have h := kernel_table i j
  unfold cycleVec
  change _ = (0 : ℚ)
  exact_mod_cast h

/-- Lines 1957–1970. The incidence vectors of the five alternating
four-cycles `C_i` form a basis of the edge weights on `K_5` with equal red
and blue degree at every label: there are ten edge weights and five
independent equations, so the solution space has dimension `10 - 5 = 5`,
and it contains the five independent vectors. Hence every such weight is a
combination `∑ a_i 1_{C_i}`. -/
theorem cycle_basis (w : Edge → ℚ)
    (bal : ∀ i : Label, ∑ e, (degreeSign i e : ℚ) * w e = 0) :
    ∃ a : Label → ℚ, ∀ e, w e = ∑ i, a i * cycleVec i e := by
  have rank : Module.finrank ℚ (LinearMap.range degreeMatrix.mulVecLin) = 5 := by
    have h : Module.finrank ℚ (LinearMap.range degreeMatrix.mulVecLin) = Fintype.card Label :=
      degree_equations_independent.rank_matrix
    simpa using h
  have dimKer : Module.finrank ℚ (LinearMap.ker degreeMatrix.mulVecLin) = 5 := by
    have rn := LinearMap.finrank_range_add_finrank_ker degreeMatrix.mulVecLin
    rw [rank, Module.finrank_pi] at rn
    simp at rn
    omega
  have wker : w ∈ LinearMap.ker degreeMatrix.mulVecLin := by
    rw [LinearMap.mem_ker]
    funext i
    rw [degreeMatrix_apply]
    exact bal i
  have indep : LinearIndependent ℚ (fun i : Label =>
      (⟨cycleVec i, LinearMap.mem_ker.mpr (cycleVec_balanced i)⟩ :
        LinearMap.ker degreeMatrix.mulVecLin)) :=
    LinearIndependent.of_comp (LinearMap.ker degreeMatrix.mulVecLin).subtype
      cycle_vectors_independent
  have top := indep.span_eq_top_of_card_eq_finrank' (by rw [dimKer]; rfl)
  have mem : (⟨w, wker⟩ : LinearMap.ker degreeMatrix.mulVecLin) ∈
      Submodule.span ℚ (Set.range (fun i : Label =>
        (⟨cycleVec i, LinearMap.mem_ker.mpr (cycleVec_balanced i)⟩ :
          LinearMap.ker degreeMatrix.mulVecLin))) := by
    rw [top]; exact Submodule.mem_top
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp mem
  refine ⟨a, fun e => ?_⟩
  have h := congrArg (fun x : LinearMap.ker degreeMatrix.mulVecLin => (x : Edge → ℚ) e) ha
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h
  exact h.symm

end Overfull.V64.FiveLabels
