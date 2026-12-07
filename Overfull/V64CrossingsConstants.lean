import Overfull.V64CrossingsSetting
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-! The numbers of the selection procedure (TeX lines 2220–2251). At a stage
with probability `β` the paper sets `θ = β/10⁸` and `δ = θ²/10³`, bounds
`|W|` by `480000 + 240000/δ`, and replaces `β` at an addition by at least
`β/(2k(480000 + 240000/δ))` with `k ≤ 5`. This last expression is an
increasing positive function of `β > 0`. Iterating it `480000` times from
`3/4` gives the absolute positive lower bound `betaMin` on the final `β`,
hence the absolute lower bounds `thetaMin`, `deltaMin` on `θ`, `δ` and the
absolute upper bound `wMax` on `|W|`. These four constants depend on
nothing. -/

namespace Overfull.V64.Crossings

/-- `θ = β/10⁸` (line 2223). -/
noncomputable def thetaOf (β : ℝ) : ℝ := β / 100000000

/-- `δ = θ²/10³` (line 2223). -/
noncomputable def deltaOf (β : ℝ) : ℝ := thetaOf β ^ 2 / 1000

/-- The bound `480000 + 240000/δ` on `|W|` (line 2232). -/
noncomputable def wBound (β : ℝ) : ℝ := 480000 + 240000 / deltaOf β

/-- The lower bound `β/(2k(480000 + 240000/δ))` with `k = 5` for the
probability after an addition (line 2248). -/
noncomputable def betaStep (β : ℝ) : ℝ := β / (2 * 5 * wBound β)

/-- The lower bound for `β` after `n` additions: initially `3/4`, and one
application of `betaStep` at each addition (lines 2246–2249). -/
noncomputable def betaFloor : ℕ → ℝ
  | 0 => 3 / 4
  | n + 1 => betaStep (betaFloor n)

/-- The absolute positive lower bound on the final `β` (line 2246). -/
noncomputable def betaMin : ℝ := betaFloor 480000

/-- The absolute positive lower bound on `θ` (line 2250). -/
noncomputable def thetaMin : ℝ := thetaOf betaMin

/-- The absolute positive lower bound on `δ` (line 2250). -/
noncomputable def deltaMin : ℝ := deltaOf betaMin

/-- The absolute upper bound on `|W|` (line 2251). -/
noncomputable def wMax : ℕ := ⌊wBound betaMin⌋₊

theorem betaFloor_zero : betaFloor 0 = 3 / 4 := rfl

theorem betaFloor_succ (n : ℕ) : betaFloor (n + 1) = betaStep (betaFloor n) := rfl

theorem thetaOf_pos {β : ℝ} (h : 0 < β) : 0 < thetaOf β :=
  div_pos h (by norm_num)

theorem deltaOf_pos {β : ℝ} (h : 0 < β) : 0 < deltaOf β :=
  div_pos (pow_pos (thetaOf_pos h) 2) (by norm_num)

theorem thetaOf_mono {β β' : ℝ} (h : β ≤ β') : thetaOf β ≤ thetaOf β' :=
  div_le_div_of_nonneg_right h (by norm_num)

theorem deltaOf_mono {β β' : ℝ} (h0 : 0 < β) (h : β ≤ β') : deltaOf β ≤ deltaOf β' :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ (thetaOf_pos h0).le (thetaOf_mono h) 2)
    (by norm_num)

theorem wBound_ge {β : ℝ} (h : 0 < β) : 480000 ≤ wBound β := by
  unfold wBound
  have pos := div_pos (by norm_num : (0 : ℝ) < 240000) (deltaOf_pos h)
  linarith

/-- The bound on `|W|` decreases when `β` increases. -/
theorem wBound_anti {β β' : ℝ} (h0 : 0 < β) (h : β ≤ β') : wBound β' ≤ wBound β := by
  unfold wBound
  have le := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 240000) (deltaOf_pos h0)
    (deltaOf_mono h0 h)
  linarith

theorem betaStep_pos {β : ℝ} (h : 0 < β) : 0 < betaStep β := by
  have w := wBound_ge h
  exact div_pos h (by linarith)

theorem betaStep_le {β : ℝ} (h : 0 < β) : betaStep β ≤ β := by
  have w := wBound_ge h
  unfold betaStep
  rw [div_le_iff₀ (by linarith)]
  have one : β * 1 ≤ β * (2 * 5 * wBound β) := mul_le_mul_of_nonneg_left (by linarith) h.le
  linarith

/-- "An increasing positive function of `β > 0`" (line 2248). -/
theorem betaStep_mono {β β' : ℝ} (h0 : 0 < β) (h : β ≤ β') : betaStep β ≤ betaStep β' := by
  have w := wBound_ge h0
  have w' := wBound_ge (h0.trans_le h)
  have a := wBound_anti h0 h
  unfold betaStep
  calc β / (2 * 5 * wBound β) ≤ β' / (2 * 5 * wBound β) :=
        div_le_div_of_nonneg_right h (by linarith)
    _ ≤ β' / (2 * 5 * wBound β') :=
        div_le_div_of_nonneg_left (h0.trans_le h).le (by linarith) (by linarith)

theorem betaFloor_pos (n : ℕ) : 0 < betaFloor n := by
  induction n with
  | zero =>
    rw [betaFloor_zero]
    norm_num
  | succ n ih =>
    rw [betaFloor_succ]
    exact betaStep_pos ih

theorem betaFloor_succ_le (n : ℕ) : betaFloor (n + 1) ≤ betaFloor n := by
  rw [betaFloor_succ]
  exact betaStep_le (betaFloor_pos n)

theorem betaFloor_anti {n m : ℕ} (h : n ≤ m) : betaFloor m ≤ betaFloor n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (betaFloor_succ_le _).trans ih

/-- "The final `β` has an absolute positive lower bound" (line 2246). -/
theorem betaMin_pos : 0 < betaMin := betaFloor_pos _

theorem betaMin_le : betaMin ≤ 3 / 4 := by
  have h := betaFloor_anti (Nat.zero_le 480000)
  rw [betaFloor_zero] at h
  exact h

/-- "`θ`, `δ` have absolute positive lower bounds" (line 2250). -/
theorem thetaMin_pos : 0 < thetaMin := thetaOf_pos betaMin_pos

theorem deltaMin_pos : 0 < deltaMin := deltaOf_pos betaMin_pos

theorem thetaMin_le {β : ℝ} (h : betaMin ≤ β) : thetaMin ≤ thetaOf β := thetaOf_mono h

theorem deltaMin_le {β : ℝ} (h : betaMin ≤ β) : deltaMin ≤ deltaOf β :=
  deltaOf_mono betaMin_pos h

/-- For `β ≤ 1` we have `θ ≤ 10⁻⁸`. -/
theorem thetaOf_le {β : ℝ} (h : β ≤ 1) : thetaOf β ≤ 1 / 100000000 :=
  div_le_div_of_nonneg_right h (by norm_num)

/-- "`|W|` has an absolute upper bound" (line 2251): a number of vertices
that is at most `480000 + 240000/δ` is at most `wMax`. -/
theorem le_wMax {β : ℝ} (h : betaMin ≤ β) {w : ℕ} (hw : (w : ℝ) ≤ wBound β) : w ≤ wMax :=
  Nat.le_floor (hw.trans (wBound_anti betaMin_pos h))

end Overfull.V64.Crossings
