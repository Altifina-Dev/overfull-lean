import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common absolute constant for the new vertices, summed cycle degrees
and the maximum number of occurrences of one arc in the circulation lemma. -/

namespace Overfull.V69.Palette.Circulation

def beta (k : ℕ) := 2400*(k+1)^2

theorem circulation_bounds (k d e : ℕ) (positive : 0 < e) :
    let s := e.sqrt+1
    let r := 2*e/s+d
    (↑(s+r) : ℝ) ≤ beta k*((d:ℝ)+Real.sqrt e) ∧
    (↑(4*(k+1)*(9*(d+r+s)+12*(8*k*r+4*k*s))) : ℝ) ≤ beta k*((d:ℝ)+Real.sqrt e) := by
  intro s r
  have sp : 0<s := Nat.succ_pos _
  have small : e≤s*s := (Nat.lt_succ_sqrt e).le
  have half : 2*e/s≤2*s := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul sp).2
    nlinarith
  have rcap : r≤2*s+d := Nat.add_le_add_right half d
  have block : 8*k*r+4*k*s ≤ 20*(k+1)*(d+s) := by
    have H := Nat.mul_le_mul_left (8*k) rcap
    nlinarith only [H,Nat.zero_le d,Nat.zero_le s,Nat.zero_le (k*d)]
  have plain : 9*(d+r+s)+12*(8*k*r+4*k*s) ≤ 300*(k+1)*(d+s) := by
    nlinarith only [block,rcap,Nat.zero_le d,Nat.zero_le s,Nat.zero_le (k*d),Nat.zero_le (k*s)]
  have a : s+r ≤ 1200*(k+1)^2*(d+s) := by
    nlinarith only [rcap,Nat.zero_le d,Nat.zero_le s,Nat.zero_le (k*d),Nat.zero_le (k*s),
      Nat.zero_le (k^2*d),Nat.zero_le (k^2*s)]
  have b : 4*(k+1)*(9*(d+r+s)+12*(8*k*r+4*k*s)) ≤ 1200*(k+1)^2*(d+s) := by
    apply (Nat.mul_le_mul_left (4*(k+1)) plain).trans_eq
    ring
  have sq : (e.sqrt : ℝ)^2 ≤ (e:ℝ) := by exact_mod_cast Nat.sqrt_le' e
  have es : 1≤(e:ℝ) := by exact_mod_cast positive
  have sr := Real.sq_sqrt (show 0≤(e:ℝ) by positivity)
  have nn := Real.sqrt_nonneg (e:ℝ)
  have ss : (s:ℝ)≤2*Real.sqrt e := by
    have A : (e.sqrt:ℝ)≤Real.sqrt e := by nlinarith
    have B : 1≤Real.sqrt e := by nlinarith
    simp only [s,Nat.cast_add,Nat.cast_one]
    linarith
  have endBound : ((1200*(k+1)^2*(d+s) : ℕ) : ℝ) ≤ beta k*((d:ℝ)+Real.sqrt e) := by
    have common : (d:ℝ)+s ≤ 2*((d:ℝ)+Real.sqrt e) := by linarith [show 0≤(d:ℝ) by positivity]
    have H := mul_le_mul_of_nonneg_left common (show 0≤1200*((k:ℝ)+1)^2 by positivity)
    push_cast [beta]
    linarith
  constructor
  · apply le_trans _ endBound; exact_mod_cast a
  · apply le_trans _ endBound; exact_mod_cast b

end Overfull.V69.Palette.Circulation
