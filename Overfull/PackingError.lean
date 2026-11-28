import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Deterministic error propagation for the stopped process in Lemma 5.4. -/

namespace Overfull.PackingError

open Finset

/-- Telescoping identity for the comparison sequence. -/
theorem product_identity (base : ℝ) (β : ℕ → ℝ) (i : ℕ) :
    base + ∑ j ∈ range i, β j * (base * ∏ h ∈ range j, (1 + β h)) =
      base * ∏ j ∈ range i, (1 + β j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, prod_range_succ, ← add_assoc, ih]
    ring

/-- The error recurrence only needs to hold up to the given index. -/
theorem discreteGronwall (base : ℝ) (β ε : ℕ → ℝ) (I : ℕ)
    (coeff : ∀ j < I, 0 ≤ β j)
    (rec : ∀ i ≤ I, ε i ≤ base + ∑ j ∈ range i, β j * ε j) :
    ∀ i ≤ I, ε i ≤ base * ∏ j ∈ range i, (1 + β j) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    apply (rec i hi).trans
    rw [← product_identity]
    apply add_le_add_right
    apply sum_le_sum
    intro j hj
    have hji := mem_range.mp hj
    exact mul_le_mul_of_nonneg_left (ih j hji (by omega)) (coeff j (by omega))

/-- Turn simultaneous bounds on centered partial sums and absolute drift errors
into the recurrence. Each tracked value is its signed deviation from target.
The index `I` may be the first stopping time on the fixed outcome. -/
theorem recurrence_of_increments {Q : Type*} (Z Y : Q → ℕ → ℝ) (ε β rem : ℕ → ℝ)
    (noise residual : ℝ) (I : ℕ) (start : ∀ q, Z q 0 = 0)
    (attained : ∀ i ≤ I, ∃ q, ε i = |Z q i|)
    (centered : ∀ q i, i ≤ I → |∑ j ∈ range i, Y q j| ≤ noise)
    (drift : ∀ q j, j < I → |Z q (j+1) - Z q j - Y q j| ≤ β j * ε j + rem j)
    (budget : ∀ i ≤ I, (∑ j ∈ range i, rem j) ≤ residual) :
    ∀ i ≤ I, ε i ≤ noise + residual + ∑ j ∈ range i, β j * ε j := by
  intro i hi
  obtain ⟨q,hq⟩ := attained i hi
  let D (j : ℕ) := Z q (j+1) - Z q j - Y q j
  have tel (n : ℕ) : Z q n = (∑ j ∈ range n, Y q j) + ∑ j ∈ range n, D j := by
    induction n with
    | zero => simp [start]
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ]
      dsimp [D]
      linarith
  have hd : (∑ j ∈ range i, |D j|) ≤ (∑ j ∈ range i, β j * ε j) + residual := by
    calc
      _ ≤ ∑ j ∈ range i, (β j * ε j + rem j) :=
        sum_le_sum fun j hj => drift q j (lt_of_lt_of_le (mem_range.mp hj) hi)
      _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add_right (budget i hi) _
  have ha := abs_add_le (∑ j ∈ range i, Y q j) (∑ j ∈ range i, D j)
  have hb := abs_sum_le_sum_abs D (range i)
  rw [hq, tel]
  linarith [centered q i hi]

/-- Fraction of edges left after removing three at each step. -/
noncomputable def survival (N : ℝ) (i : ℕ) : ℝ := 1 - 3 * i / N

private theorem survival_succ (N : ℝ) (j : ℕ) :
    survival N (j+1) = survival N j - 3/N := by
  unfold survival
  push_cast
  ring

/-- The discrete harmonic sum is bounded by the integral up to this same step. -/
theorem reciprocal_sum (N : ℝ) (hN : 0 < N) (i : ℕ) (positive : ∀ j ≤ i, 0 < survival N j) :
    (∑ j ∈ range i, 1/(N * survival N j)) ≤ -Real.log (survival N i)/3 := by
  induction i with
  | zero => simp [survival]
  | succ i ih =>
    have hcur := positive i (by omega)
    have hnxt := positive (i+1) le_rfl
    have hlog := Real.log_le_sub_one_of_pos (div_pos hnxt hcur)
    rw [Real.log_div hnxt.ne' hcur.ne'] at hlog
    have slope : survival N (i+1)/survival N i - 1 = -(3/(N * survival N i)) := by
      rw [survival_succ]
      field_simp
      ring
    rw [slope] at hlog
    rw [show 3 / (N * survival N i) = 3 * (1 / (N * survival N i)) by ring] at hlog
    rw [sum_range_succ]
    linarith [ih (fun j hj => positive j (by omega))]

/-- The manuscript's product estimate at the prescribed survival schedule. -/
theorem packing_product (N K : ℝ) (hN : 0 < N) (hK : 0 ≤ K) (i : ℕ)
    (positive : ∀ j ≤ i, 0 < survival N j) :
    (∏ j ∈ range i, (1 + K/(N * survival N j))) ≤ (survival N i) ^ (-K/3) := by
  have coeff : (∑ j ∈ range i, K/(N * survival N j)) =
      K * ∑ j ∈ range i, 1/(N * survival N j) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  calc
    _ ≤ ∏ j ∈ range i, Real.exp (K/(N * survival N j)) := by
      apply prod_le_prod₀
      · intro j hj
        have := positive j (Nat.le_of_lt (mem_range.mp hj))
        positivity
      · intro j _
        simpa only [add_comm] using Real.add_one_le_exp (K/(N * survival N j))
    _ = Real.exp (∑ j ∈ range i, K/(N * survival N j)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (Real.log (survival N i) * (-K/3)) := by
      apply Real.exp_le_exp.mpr
      rw [coeff]
      have h := mul_le_mul_of_nonneg_left (reciprocal_sum N hN i positive) hK
      linarith
    _ = _ := (Real.rpow_def_of_pos (positive i le_rfl) _).symm

/-- Finite form of the comparison with half the square of survival. The lower
bound on `m` is explicit once the exponent gap is positive. -/
private theorem below_half_square {m κ K s : ℝ} (hK : 0 ≤ K)
    (gap : κ * (2 + K/3) < 1/4)
    (large : Real.exp (Real.log 4 / (1/4 - κ*(2 + K/3))) ≤ m)
    (floorBound : m ^ (-κ) ≤ s) :
    2 * m ^ (-(1/4) : ℝ) * s ^ (-K/3) ≤ s^2/2 := by
  have hm := lt_of_lt_of_le (Real.exp_pos _) large
  have hs := lt_of_lt_of_le (Real.rpow_pos_of_pos hm _) floorBound
  have logm := Real.log_le_log (Real.exp_pos _) large
  rw [Real.log_exp] at logm
  have posGap : 0 < 1/4 - κ*(2 + K/3) := by linarith
  have log4 := (div_le_iff₀ posGap).mp logm
  have logs := Real.log_le_log (Real.rpow_pos_of_pos hm _) floorBound
  rw [Real.rpow_def_of_pos hm, Real.log_exp] at logs
  have mult := mul_le_mul_of_nonneg_right logs (show 0 ≤ 2+K/3 by linarith)
  have comparison : Real.log 4 + Real.log m * (-(1/4)) + Real.log s * (-K/3) ≤
      Real.log s + Real.log s := by nlinarith
  have hb := Real.exp_le_exp.mpr comparison
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<4),
    ← Real.rpow_def_of_pos hm, ← Real.rpow_def_of_pos hs,
    Real.exp_add, Real.exp_log hs] at hb
  nlinarith

/-- Exclude a first bad index. The recurrence is only assumed when all earlier
errors are below the threshold, so it applies up to and including a hypothetical
first failure. The proof does not require the stopped process to run beyond it. -/
theorem no_first_bad (m κ N K : ℝ) (I : ℕ) (ε : ℕ → ℝ)
    (hN : 0 < N) (hK : 0 ≤ K) (gap : κ*(2 + K/3) < 1/4)
    (large : Real.exp (Real.log 4 / (1/4 - κ*(2 + K/3))) ≤ m)
    (floorBound : ∀ i ≤ I, m ^ (-κ) ≤ survival N i)
    (rec : ∀ i ≤ I, (∀ j < i, ε j ≤ (survival N j)^2/2) →
      ε i ≤ 2*m^(-(1/4) : ℝ) + ∑ j ∈ range i, K/(N*survival N j) * ε j) :
    ∀ i ≤ I, ε i ≤ (survival N i)^2/2 := by
  have hm := lt_of_lt_of_le (Real.exp_pos _) large
  have spos (j) (hj : j ≤ I) := lt_of_lt_of_le (Real.rpow_pos_of_pos hm _) (floorBound j hj)
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have rc (j) (hj : j ≤ i) := rec j (hj.trans hi)
      (fun h hh => ih h (by omega) (by omega))
    have coeff (j) (hj : j < i) : 0 ≤ K/(N*survival N j) :=
      div_nonneg hK (mul_nonneg hN.le (spos j (by omega)).le)
    have bound := discreteGronwall (2*m^(-(1/4) : ℝ)) (fun j => K/(N*survival N j))
      ε i coeff rc i le_rfl
    have product := packing_product N K hN hK i (fun j hj => spos j (hj.trans hi))
    have basePos : 0 ≤ 2*m^(-(1/4) : ℝ) := by positivity
    exact (bound.trans (mul_le_mul_of_nonneg_left product basePos)).trans
      (below_half_square hK gap large (floorBound i hi))

/-- Sum the two deterministic terms in the drift estimate on p. 30.
The count condition is weaker than the manuscript's bound of N/3 steps. -/
theorem residual_sum (m N K : ℝ) (hm : 0 < m) (hN : 0 < N) (hK : 0 ≤ K)
    (i : ℕ) (steps : (i : ℝ) ≤ N) (positive : ∀ j ≤ i, 0 < survival N j) :
    (∑ j ∈ range i, K*(1/(m*N*survival N j) + 1/N^2)) ≤
      K*((-Real.log (survival N i)/3)/m + 1/N) := by
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hK
  rw [sum_add_distrib]
  have split (j) : 1/(m*N*survival N j) = (1/(N*survival N j))/m := by ring
  have factor : (∑ j ∈ range i, 1/(m*N*survival N j)) =
      (∑ j ∈ range i, 1/(N*survival N j))/m := by
    simp only [split, div_eq_mul_inv, sum_mul]
  rw [factor]
  apply add_le_add (div_le_div_of_nonneg_right (reciprocal_sum N hN i positive) hm.le)
  have h := div_le_div_of_nonneg_right steps (sq_nonneg N)
  have hn : N/N^2 = 1/N := by field_simp
  rw [hn] at h
  simpa [div_eq_mul_inv] using h

/-- On an outcome having the stated centered-sum and drift bounds through
`I`, the error is below the stopping threshold even at `I`. The residual
budget is an explicit scalar inequality in the input parameters. -/
theorem no_bad_on_outcome {Q : Type*} (m κ N K : ℝ) (I : ℕ)
    (Z Y : Q → ℕ → ℝ) (ε : ℕ → ℝ) (hN : 0 < N) (hK : 0 ≤ K)
    (gap : κ*(2+K/3) < 1/4)
    (large : Real.exp (Real.log 4 / (1/4 - κ*(2+K/3))) ≤ m)
    (floorBound : ∀ i ≤ I, m ^ (-κ) ≤ survival N i) (steps : (I:ℝ) ≤ N)
    (small : K*((κ*Real.log m/3)/m + 1/N) ≤ m^(-(1/4) : ℝ))
    (start : ∀ q, Z q 0 = 0) (attained : ∀ i ≤ I, ∃ q, ε i = |Z q i|)
    (centered : ∀ q i, i ≤ I → |∑ j ∈ range i, Y q j| ≤ m^(-(1/4) : ℝ))
    (drift : ∀ q j, j < I → |Z q (j+1)-Z q j-Y q j| ≤
      K/(N*survival N j)*ε j + K*(1/(m*N*survival N j)+1/N^2)) :
    ∀ i ≤ I, ε i ≤ (survival N i)^2/2 := by
  have hm := lt_of_lt_of_le (Real.exp_pos _) large
  have hs (j) (hj : j ≤ I) := lt_of_lt_of_le (Real.rpow_pos_of_pos hm _) (floorBound j hj)
  have budget (i) (hi : i ≤ I) :
      (∑ j ∈ range i, K*(1/(m*N*survival N j)+1/N^2)) ≤ m^(-(1/4) : ℝ) := by
    have logFloor := Real.log_le_log (Real.rpow_pos_of_pos hm _) (floorBound i hi)
    rw [Real.rpow_def_of_pos hm, Real.log_exp] at logFloor
    have hlog : -Real.log (survival N i)/3 ≤ κ*Real.log m/3 := by nlinarith
    apply (residual_sum m N K hm hN hK i ((Nat.cast_le.mpr hi).trans steps)
      (fun j hj => hs j (hj.trans hi))).trans
    apply le_trans _ small
    exact mul_le_mul_of_nonneg_left (add_le_add_left (div_le_div_of_nonneg_right hlog hm.le) _) hK
  have recurrence := recurrence_of_increments Z Y ε (fun j => K/(N*survival N j))
    (fun j => K*(1/(m*N*survival N j)+1/N^2)) _ _ I start attained centered drift budget
  apply no_first_bad m κ N K I ε hN hK gap large floorBound
  intro i hi _
  simpa only [two_mul] using recurrence i hi

end Overfull.PackingError
