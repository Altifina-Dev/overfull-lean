import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-! The color division in the one-step palette bisection. The initial
fractional choice can be replaced by one with the same coordinate sums and
at most one fractional color per coordinate, regardless of the color count. -/

namespace Overfull.V64.ColorRounding

open Finset
open scoped Classical

variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def fractional (p : I → ℝ) : Finset I :=
  univ.filter fun i => 0 < p i ∧ p i < 1

private theorem mem_fractional {p : I → ℝ} {i : I} :
    i ∈ fractional p ↔ 0 < p i ∧ p i < 1 := by simp [fractional]

/-- In a null direction supported only on fractional coordinates, one may
move to the first boundary of the cube. At least one strictly fractional
coordinate thereby becomes integral. -/
private theorem move_to_boundary (p g : I → ℝ) (box : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (supported : ∀ i, g i ≠ 0 → i ∈ fractional p) (active : ∃ i, g i ≠ 0) :
    ∃ t : ℝ, (∀ i, 0 ≤ p i + t * g i ∧ p i + t * g i ≤ 1) ∧
      fractional (fun i => p i + t * g i) ⊂ fractional p := by
  let F := univ.filter fun i => g i ≠ 0
  let limit i := if 0 < g i then (1 - p i) / g i else -p i / g i
  have nonempty : F.Nonempty := by
    obtain ⟨i, hi⟩ := active
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨z, hz, least⟩ := exists_min_image F limit nonempty
  have minimum (i : I) (hi : g i ≠ 0) : limit z ≤ limit i :=
    least i (mem_filter.mpr ⟨mem_univ _, hi⟩)
  have pos (i : I) (hi : g i ≠ 0) : 0 < limit i := by
    obtain ⟨lo, up⟩ := mem_fractional.mp (supported i hi)
    by_cases v : 0 < g i
    · simpa only [limit, ite_eq_left v] using div_pos (sub_pos.mpr up) v
    · simpa only [limit, ite_eq_right v] using div_pos_of_neg_of_neg (neg_neg_of_pos lo)
        (lt_of_le_of_ne (le_of_not_gt v) hi)
  have nz : g z ≠ 0 := (mem_filter.mp hz).2
  have tpos := pos z nz
  refine ⟨limit z, ?_, ?_⟩
  · intro i
    by_cases hi : g i = 0
    · simpa [hi] using box i
    have bound := minimum i hi
    by_cases v : 0 < g i
    · rw [show limit i = (1-p i)/g i from ite_eq_left v, le_div_iff₀ v] at bound
      exact ⟨add_nonneg (box i).1 (mul_nonneg tpos.le v.le), by linarith⟩
    · have neg : g i < 0 := lt_of_le_of_ne (le_of_not_gt v) hi
      rw [show limit i = -p i/g i from ite_eq_right v, le_div_iff_of_neg neg] at bound
      exact ⟨by linarith, by linarith [(box i).2, mul_nonpos_of_nonneg_of_nonpos tpos.le neg.le]⟩
  · apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro i hi
      by_cases hg : g i = 0
      · simpa [mem_fractional, hg] using hi
      · exact supported i hg
    · intro eq
      have inside := mem_fractional.mp (eq ▸ supported z nz :
        z ∈ fractional (fun i => p i + limit z * g i))
      by_cases v : 0 < g z
      · rw [show limit z = (1-p z)/g z from ite_eq_left v, div_mul_cancel₀ _ nz] at inside
        linarith [inside.2]
      · rw [show limit z = -p z/g z from ite_eq_right v, div_mul_cancel₀ _ nz] at inside
        linarith [inside.1]

/-- Preserve all row sums exactly while reducing the number of fractional
columns to at most the number of rows. The columns may repeat. -/
theorem sparsify (v : I → J → ℝ) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    ∃ y : I → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
      (∑ i, y i • v i) = (∑ i, p i • v i) ∧ (fractional y).card ≤ Fintype.card J := by
  let Good (n : ℕ) := ∃ y : I → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
    (∑ i, y i • v i) = (∑ i, p i • v i) ∧ (fractional y).card = n
  have someGood : ∃ n, Good n := ⟨_, p, hp, rfl, rfl⟩
  obtain ⟨y, box, total, count⟩ := Nat.find_spec someGood
  refine ⟨y, box, total, ?_⟩
  by_contra! tooMany
  let F := fractional y
  have dep : ¬LinearIndependent ℝ (fun i : F => v i.val) := by
    intro ind
    have bound := ind.fintype_card_le_finrank
    rw [Module.finrank_pi_fintype, Fintype.card_coe] at bound
    exact tooMany.not_ge (by simpa using bound)
  obtain ⟨g, relation, z, nonzero⟩ := Fintype.not_linearIndependent_iff.mp dep
  let dir i := if hi : i ∈ F then g ⟨i,hi⟩ else 0
  have onF (i : F) : dir i.val = g i := dite_eq_left i.property
  have support (i : I) (h : dir i ≠ 0) : i ∈ fractional y := by
    by_contra hi
    exact h (dite_eq_right hi)
  have null : (∑ i, dir i • v i) = 0 := by
    calc
      _ = ∑ i ∈ F, dir i • v i := (sum_subset (subset_univ F) fun i _ hi => by
        rw [show dir i = 0 from dite_eq_right hi, zero_smul]).symm
      _ = ∑ i : F, g i • v i.val := by rw [← sum_coe_sort F]; simp only [onF]
      _ = 0 := relation
  obtain ⟨t, valid, smaller⟩ := move_to_boundary y dir box support ⟨z.val, (onF z).trans_ne nonzero⟩
  have same : (∑ i, (y i + t * dir i) • v i) = ∑ i, p i • v i := by
    simp only [add_smul, mul_smul, sum_add_distrib, ← Finset.smul_sum, null, smul_zero, add_zero, total]
  have least := Nat.find_min' someGood (show Good _ from ⟨_, valid, same, rfl⟩)
  have strict := card_lt_card smaller
  omega

end Overfull.V64.ColorRounding
