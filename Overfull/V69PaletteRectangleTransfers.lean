import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Splitting transfers between the positive and negative entries of a row
and averaging over the common allowed rows in Lemma 5.6. -/

namespace Overfull.V69.Palette.Rectangles
open Finset
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y]

noncomputable def couple (a : X → ℝ) (b : Y → ℝ) (x : X) (y : Y) : ℝ :=
  a x * b y / ∑ t, a t

omit [Fintype Y] in
theorem couple_nonneg {a : X → ℝ} {b : Y → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y)
    (x : X) (y : Y) : 0 ≤ couple a b x y :=
  div_nonneg (mul_nonneg (ha x) (hb y)) (sum_nonneg (fun z _ => ha z))

theorem couple_left {a : X → ℝ} {b : Y → ℝ} (ha : ∀ x, 0 ≤ a x)
    (balance : ∑ x, a x = ∑ y, b y) (x : X) : ∑ y, couple a b x y = a x := by
  by_cases zero : ∑ t, a t = 0
  · have eq := (sum_eq_zero_iff_of_nonneg (fun t _ => ha t)).mp zero x (mem_univ _)
    simp [couple,eq]
  · simp only [couple,← sum_div,← mul_sum,← balance]
    exact mul_div_cancel_right₀ _ zero

theorem couple_right {a : X → ℝ} {b : Y → ℝ} (hb : ∀ y, 0 ≤ b y)
    (balance : ∑ x, a x = ∑ y, b y) (y : Y) : ∑ x, couple a b x y = b y := by
  by_cases zero : ∑ t, a t = 0
  · have eq := (sum_eq_zero_iff_of_nonneg (fun t _ => hb t)).mp (balance ▸ zero) y (mem_univ _)
    simp [couple,eq]
  · simp only [couple,← sum_div,← sum_mul]
    exact mul_div_cancel_left₀ _ zero

variable {R C : Type*} [Fintype R] [Fintype C]

noncomputable def source (g : R → C → ℝ) (v : R) (i : C) := max (-(g v i)) 0
noncomputable def target (g : R → C → ℝ) (v : R) (i : C) := max (g v i) 0

omit [Fintype R] [Fintype C] in
theorem target_sub_source (g : R → C → ℝ) (v : R) (i : C) :
    target g v i - source g v i = g v i := by
  dsimp [source,target]
  simp only [max_def]
  split_ifs <;> linarith

omit [Fintype R] [Fintype C] in
theorem target_add_source (g : R → C → ℝ) (v : R) (i : C) :
    target g v i + source g v i = |g v i| := by
  dsimp [source,target]
  rw [abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

noncomputable def transfer (g : R → C → ℝ) (v : R) (i j : C) : ℝ :=
  couple (source g v) (target g v) i j

omit [Fintype R] in
theorem transfer_marginals (g : R → C → ℝ) (row : ∀ v, ∑ i, g v i = 0) (v : R) :
    (∀ i, ∑ j, transfer g v i j = source g v i) ∧
    (∀ j, ∑ i, transfer g v i j = target g v j) := by
  have bal : ∑ i, source g v i = ∑ j, target g v j := by
    have H := row v
    simp_rw [← target_sub_source g v] at H
    rw [sum_sub_distrib] at H
    linarith
  exact ⟨couple_left (fun _ => le_max_right _ _) bal,
    couple_right (fun _ => le_max_right _ _) bal⟩

omit [Fintype R] in
theorem transfer_nonneg (g : R → C → ℝ) (v : R) (i j : C) : 0 ≤ transfer g v i j :=
  couple_nonneg (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) i j

omit [Fintype R] in
theorem transfer_support {g : R → C → ℝ} {v : R} {i j : C} (pos : 0 < transfer g v i j) :
    g v i < 0 ∧ 0 < g v j := by
  constructor
  · by_contra! h
    have z : source g v i = 0 := max_eq_right (by linarith)
    simp [transfer,couple,z] at pos
  · by_contra! h
    have z : target g v j = 0 := max_eq_right h
    simp [transfer,couple,z] at pos

variable [DecidableEq R]
def common (ban : C → Finset R) (i j c : C) : Finset R := (ban i ∪ ban j ∪ ban c)ᶜ

omit [Fintype C] in
theorem common_large (ban : C → Finset R) (sparse : ∀ i, 12*(ban i).card ≤ Fintype.card R)
    (i j c : C) : 3*Fintype.card R ≤ 4*(common ban i j c).card := by
  have hu := card_union_le (ban i ∪ ban j) (ban c)
  have hv := card_union_le (ban i) (ban j)
  have hc := card_le_univ (ban i ∪ ban j ∪ ban c)
  rw [common,card_compl]
  have hi := sparse i
  have hj := sparse j
  have hk := sparse c
  omega

noncomputable def spread (ban : C → Finset R) (i j c : C) (v : R) : ℝ :=
  if v ∈ common ban i j c then 1/((common ban i j c).card : ℝ) else 0

omit [Fintype C] in
theorem spread_sum [Nonempty R] (ban : C → Finset R)
    (sparse : ∀ i, 12*(ban i).card ≤ Fintype.card R) (i j c : C) :
    ∑ v, spread ban i j c v = 1 := by
  have pos := Fintype.card_pos (α := R)
  have bound := common_large ban sparse i j c
  have cnt : (((common ban i j c).card : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show (common ban i j c).card ≠ 0 by omega)
  simp [spread,cnt]

omit [Fintype C] in
theorem spread_bounds [Nonempty R] (ban : C → Finset R)
    (sparse : ∀ i, 12*(ban i).card ≤ Fintype.card R) (i j c : C) (v : R) :
    0 ≤ spread ban i j c v ∧ spread ban i j c v ≤ 4/(3*(Fintype.card R:ℝ)) := by
  have rn : (0:ℝ) < Fintype.card R := by exact_mod_cast (Fintype.card_pos (α := R))
  have bound : 3*(Fintype.card R:ℝ) ≤ 4*((common ban i j c).card:ℝ) := by
    exact_mod_cast common_large ban sparse i j c
  have cn : (0:ℝ) < (common ban i j c).card := by linarith
  unfold spread
  split_ifs
  · exact ⟨by positivity, (div_le_div_iff₀ cn (by positivity)).mpr (by linarith)⟩
  · exact ⟨le_rfl,by positivity⟩

end Overfull.V69.Palette.Rectangles
