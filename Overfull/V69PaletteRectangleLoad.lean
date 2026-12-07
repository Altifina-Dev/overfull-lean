import Overfull.V69PaletteRectangleAssembly

/-! Per-cell load in the two families of routed rectangles. -/

namespace Overfull.V69.Palette.Rectangles
open Finset
open scoped Classical

variable {C R : Type*} [Fintype C] [Fintype R] [DecidableEq R] [DecidableEq C]

def cell (v : R) (i : C) (w : R) (j : C) : ℝ := if w = v then if j = i then 1 else 0 else 0

omit [Fintype R] [Fintype C] in
theorem cell_nonneg (v : R) (i : C) (w : R) (j : C) : 0 ≤ cell v i w j := by
  simp [cell, apply_ite (fun x : ℝ => 0 ≤ x)]

omit [Fintype R] [DecidableEq R] in
private theorem uniform_score (A : C → C → ℝ) (a : C) :
    (∑ i, ∑ j, ∑ c, A i j * ((if i=a then 1 else 0) + (if j=a then 1 else 0) +
      (if c=a then 1 else 0))) =
      ((∑ j, A a j) + ∑ i, A i a)*(Fintype.card C:ℝ) + ∑ i, ∑ j, A i j := by
  simp only [mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    sum_ite_eq',mem_univ,ite_true]
  simp [mul_comm]
  simp only [←sum_mul]
  ring

variable (g : R → C → ℝ) (ban : C → Finset R)
variable [Nonempty R] [Nonempty C]

theorem load_bound (sparse : ∀ i, 12*(ban i).card ≤ Fintype.card R)
    (row : ∀ v, ∑ i, g v i = 0) (col : ∀ i, ∑ v, g v i = 0)
    {h : ℝ} (hh : 0 ≤ h) (small : ∀ v i, |g v i| ≤ h) (x : R) (a : C) :
    ∑ t : Term R C, mass g ban t * (rect t).ends (cell x a) ≤ 13*h := by
  let n : ℝ := Fintype.card R
  let k : ℝ := Fintype.card C
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos (α := R))
  have hk : 0 < k := by dsimp [k]; exact_mod_cast (Fintype.card_pos (α := C))
  let B := 4/(3*n)/k
  have bpos : 0 ≤ B := by dsimp [B]; positivity
  let A (i j : C) := ∑ v, transfer g v i j
  have Apos (i j : C) : 0 ≤ A i j := sum_nonneg (fun _ _ => transfer_nonneg ..)
  have column (b : C) : (∑ j, A b j) + ∑ i, A i b ≤ n*h := by
    dsimp only [A]
    rw [sum_comm (f := fun j v => transfer g v b j),sum_comm (f := fun i v => transfer g v i b)]
    simp_rw [(transfer_marginals g row _).1,(transfer_marginals g row _).2]
    rw [add_comm,←sum_add_distrib]
    simp_rw [target_add_source]
    simpa [n] using sum_le_sum (s := univ) (fun v _ => small v b)
  have all : ∑ i, ∑ j, A i j ≤ k*(n*h) := by
    have single (i : C) : ∑ j, A i j ≤ n*h := by
      have := column i
      linarith only [this,sum_nonneg (s := univ) (fun j _ => Apos j i)]
    simpa [k] using sum_le_sum (s := univ) (fun i _ => single i)
  let d (i : C) : ℝ := if i = a then 1 else 0
  have dp (i : C) : 0 ≤ d i := by dsimp only [d]; split_ifs <;> norm_num
  have atCell (i j c : C) :
      ∑ w, routed g ban i j c w * (2*(cell x a w i + cell x a w j + cell x a w c)) ≤
        (2*B) * (A i j * (d i + d j + d c)) := by
    rw [sum_eq_single x]
    · simp only [cell]
      have coarse := mul_le_mul_of_nonneg_left (share_bounds ban sparse i j c x).2 (Apos i j)
      change A i j * share ban i j c x ≤ A i j * B at coarse
      change A i j * share ban i j c x * (2*(d i + d j + d c)) ≤ _
      nlinarith only [mul_le_mul_of_nonneg_right coarse (by positivity : 0 ≤ 2*(d i + d j + d c))]
    · intro w _ hw
      simp [cell,hw]
    · simp
  rw [total_ends g ban sparse row col]
  have orig : (∑ v, ∑ i, |g v i| * cell x a v i) = |g x a| := by
    simp [cell,mul_ite]
  rw [orig]
  have score := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ =>
    sum_le_sum (s := univ) (fun c _ => atCell i j c)))
  simp only [←mul_sum] at score
  change _ ≤ 2*B*(_ : ℝ) at score
  have U : (∑ i, ∑ j, ∑ c, A i j * (d i + d j + d c)) =
    ((∑ j, A a j) + ∑ i, A i a)*k + ∑ i, ∑ j, A i j := uniform_score A a
  simp only [←mul_sum] at U
  rw [U] at score
  have budget := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right (column a) hk.le) all) (show 0 ≤ 2*B by positivity)
  have simpl : 2*B*(n*h*k + k*(n*h)) = (16/3)*h := by
    dsimp [B]
    field_simp
    ring
  rw [simpl] at budget
  linarith only [score,budget,small x a,hh]

end Overfull.V69.Palette.Rectangles
