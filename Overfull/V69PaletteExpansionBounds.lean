import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform numerical estimates for the union bound on random matchings. -/

namespace Overfull.V69.Palette.Template

theorem choose_upper (n j : ℕ) (hj : 0 < j) : (n.choose j : ℝ) ≤ (3*(n:ℝ)/j)^j := by
  have jp : (0:ℝ) < j := by exact_mod_cast hj
  have fp : (0:ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  have bound : (j:ℝ)^j ≤ 3^j * j.factorial := by
    apply (div_le_iff₀ fp).mp
    calc
      _ ≤ Real.exp j := Real.pow_div_factorial_le_exp j jp.le j
      _ = Real.exp 1 ^ j := by simp
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  apply (Nat.choose_le_pow_div (α := ℝ) j n).trans
  rw [div_pow,mul_pow,div_le_div_iff₀ fp (pow_pos jp _)]
  nlinarith only [mul_le_mul_of_nonneg_left bound (pow_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) j)]

/-- Union bound for a set of size `j` whose images under all 64 matchings
lie in a set of size `2j`. -/
theorem small_sets_bound (s j : ℕ) (hj : 0 < j) (small : 4*j ≤ s) :
    (s.choose j : ℝ) * (s.choose (2*j) : ℝ) * (((2*j : ℕ) : ℝ)/s)^(j*64) ≤
      (1/8:ℝ)^j := by
  have jp : (0:ℝ) < j := by exact_mod_cast hj
  have sp : (0:ℝ) < s := by exact_mod_cast (show 0<s by omega)
  let t := (2*(j:ℝ))/s
  have tp : 0 < t := by dsimp [t]; positivity
  have half : t ≤ 1/2 := by
    apply (div_le_iff₀ sp).mpr
    have H : 4*(j:ℝ) ≤ s := by exact_mod_cast small
    linarith
  have fact : 3*(s:ℝ)/j = 6/t := by dsimp [t]; field_simp; ring
  have a := choose_upper s j hj
  have b := choose_upper s (2*j) (by omega)
  have lower : (3*(s:ℝ)/((2*j:ℕ):ℝ)) ≤ 3*s/j :=
    div_le_div_of_nonneg_left (by positivity) jp (by exact_mod_cast (show j≤2*j by omega))
  have b' := b.trans (pow_le_pow_left₀ (by positivity) lower (2*j))
  have ct := mul_le_mul a b' (Nat.cast_nonneg _) (by positivity)
  push_cast
  change _ * _ * t^(j*64) ≤ _
  calc
    _ ≤ (3*(s:ℝ)/j)^j * (3*(s:ℝ)/j)^(2*j) * t^(j*64) :=
      mul_le_mul_of_nonneg_right ct (pow_nonneg tp.le _)
    _ = ((6/t)^3 * t^64)^j := by
      rw [fact,←pow_add,show j + 2*j = 3*j by omega,pow_mul,
        Nat.mul_comm j 64,pow_mul,mul_pow]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      have reduce : (6/t)^3 * t^64 = 216*t^61 := by
        rw [show (64:ℕ) = 61+3 by decide,pow_add,div_pow]
        field_simp
        norm_num
      rw [reduce]
      have p := pow_le_pow_left₀ tp.le half 61
      norm_num at p ⊢
      linarith

/-- Two sets with more than a quarter of the vertices each are joined,
apart from outcomes having total probability at most `(1/8)^s`. -/
theorem large_sets_bound (s j b : ℕ) (hs : 0 < s) (hj : s < 4*j) (hb : s < 4*b)
    (bs : b ≤ s) :
    (4:ℝ)^s * (((s-b:ℕ):ℝ)/s)^(j*64) ≤ (1/8:ℝ)^s := by
  have sp : (0:ℝ) < s := by exact_mod_cast hs
  have ratio : (((s-b:ℕ):ℝ)/s) ≤ 3/4 := by
    apply (div_le_iff₀ sp).mpr
    rw [Nat.cast_sub bs]
    have big : (s:ℝ) < 4*b := by exact_mod_cast hb
    linarith
  have exponent : 16*s ≤ j*64 := by omega
  have p := (pow_le_pow_left₀ (by positivity) ratio (j*64)).trans
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) exponent)
  calc
    _ ≤ (4:ℝ)^s*(3/4)^(16*s) := mul_le_mul_of_nonneg_left p (by positivity)
    _ = (4*(3/4:ℝ)^16)^s := by rw [pow_mul,mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by norm_num) _

end Overfull.V69.Palette.Template
