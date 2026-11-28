import Overfull.PackingError

/-! Finite conditional exponential bounds for the stopped triangle-packing
process in Section 5.3. Outcomes may be entire trajectories. Histories
group outcomes for the conditional means and variances at each step. -/

namespace Overfull.PackingError
open Finset

variable {Ω K Q : Type*} [Fintype Ω]

omit [Fintype Ω] in
/-- The one-step bound also works on a history with probability zero.
The mean and second moment are unnormalised sums on the history. -/
theorem exponential_increment (S : Finset Ω) (p Y : Ω → ℝ) (θ v : ℝ)
    (hp : ∀ a ∈ S, 0 ≤ p a) (small : ∀ a ∈ S, |θ * Y a| ≤ 1)
    (center : ∑ a ∈ S, p a * Y a = 0)
    (second : ∑ a ∈ S, p a * Y a ^ 2 ≤ (∑ a ∈ S, p a) * v) :
    ∑ a ∈ S, p a * Real.exp (θ * Y a) ≤ (∑ a ∈ S, p a) * Real.exp (θ^2 * v) := by
  have poly : (∑ a ∈ S, p a * (1 + θ * Y a + (θ * Y a)^2)) =
      (∑ a ∈ S, p a) + θ * (∑ a ∈ S, p a * Y a) + θ^2 * (∑ a ∈ S, p a * Y a^2) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring
  have step := sum_le_sum (s := S) (fun a ha =>
    mul_le_mul_of_nonneg_left (show Real.exp (θ*Y a) ≤ 1 + θ*Y a + (θ*Y a)^2 by
      have err := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (small a ha))).2
      linarith) (hp a ha))
  rw [poly, center, mul_zero, add_zero] at step
  have mass : 0 ≤ ∑ a ∈ S, p a := sum_nonneg hp
  calc
    _ ≤ _ := step
    _ ≤ (∑ a ∈ S, p a) * (1 + θ^2 * v) := by
      nlinarith only [mul_le_mul_of_nonneg_left second (sq_nonneg θ)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (θ^2*v)]) mass

theorem history_moment [Fintype K] [DecidableEq K] (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a)
    (unitMass : ∑ a, p a = 1) (key : ℕ → Ω → K) (past : ℕ → K → ℝ)
    (Y : ℕ → Ω → ℝ) (θ v : ℝ) (T : ℕ)
    (start : ∀ a, past 0 (key 0 a) = 0)
    (update : ∀ j < T, ∀ a, past (j+1) (key (j+1) a) = past j (key j a) + Y j a)
    (small : ∀ j < T, ∀ a, |θ * Y j a| ≤ 1)
    (center : ∀ j < T, ∀ k, ∑ a ∈ univ.filter (fun a => key j a = k), p a * Y j a = 0)
    (second : ∀ j < T, ∀ k, let S := univ.filter (fun a => key j a = k)
      ∑ a ∈ S, p a * (Y j a)^2 ≤ (∑ a ∈ S, p a) * v) :
    ∀ j ≤ T, (∑ a, p a * Real.exp (θ * past j (key j a))) ≤ Real.exp (θ^2*v)^j := by
  intro j
  induction j with
  | zero => intro _; simp [start, unitMass]
  | succ j ih =>
    intro hj
    have hj' : j < T := hj
    let F (k : K) := univ.filter (fun a => key j a = k)
    have per (k : K) : (∑ a ∈ F k, p a * Real.exp (θ * past (j+1) (key (j+1) a))) ≤
        (∑ a ∈ F k, p a * Real.exp (θ * past j (key j a))) * Real.exp (θ^2*v) := by
      have inc := exponential_increment (F k) p (Y j) θ v (fun a _ => hp a)
        (fun a _ => small j hj' a) (center j hj' k) (second j hj' k)
      calc
        _ = (∑ a ∈ F k, p a * Real.exp (θ * Y j a)) * Real.exp (θ * past j k) := by
          rw [sum_mul]
          apply sum_congr rfl
          intro a ha
          rw [update j hj', (mem_filter.mp ha).2, mul_add, Real.exp_add]
          ring
        _ ≤ ((∑ a ∈ F k, p a) * Real.exp (θ^2*v)) * Real.exp (θ * past j k) :=
          mul_le_mul_of_nonneg_right inc (Real.exp_pos _).le
        _ = _ := by
          rw [mul_right_comm, sum_mul]
          congr 1
          exact sum_congr rfl (fun a ha => by rw [(mem_filter.mp ha).2])
    calc
      _ = ∑ k, ∑ a ∈ F k, p a * Real.exp (θ * past (j+1) (key (j+1) a)) :=
        (sum_fiberwise univ (key j) _).symm
      _ ≤ _ := sum_le_sum (fun k _ => per k)
      _ = (∑ a, p a * Real.exp (θ * past j (key j a))) * Real.exp (θ^2*v) := by
        rw [← sum_mul, sum_fiberwise]
      _ ≤ _ := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right (ih hj'.le) (Real.exp_pos _).le

/-- A simultaneous exponential bound selects one positive-probability
trajectory on which all tests pass. Indices can include both signs and all
times, so the selected trajectory is common to all stopped partial sums. -/
theorem common_outcome [Fintype Q] (p : Ω → ℝ) (Z : Q → Ω → ℝ) (θ a M : ℝ)
    (hp : ∀ w, 0 ≤ p w) (unitMass : ∑ w, p w = 1) (positive : 0 < θ)
    (moments : ∀ q, ∑ w, p w * Real.exp (θ*Z q w) ≤ M)
    (room : (Fintype.card Q : ℝ)*M < Real.exp (θ*a)) :
    ∃ w, 0 < p w ∧ ∀ q, Z q w < a := by
  classical
  by_contra! fail
  have dominating (w : Ω) : p w * Real.exp (θ*a) ≤ ∑ q, p w * Real.exp (θ * Z q w) := by
    rcases (hp w).eq_or_lt with h | h
    · simp [← h]
    obtain ⟨q,hq⟩ := fail w h
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hq positive.le))
      (hp w)).trans (single_le_sum (fun i _ => mul_nonneg (hp w) (Real.exp_pos (θ * Z i w)).le) (mem_univ q))
  have low := sum_le_sum (s := univ) (fun w _ => dominating w)
  rw [← sum_mul, unitMass, one_mul, sum_comm] at low
  have high := sum_le_sum (s := univ) (fun q _ => moments q)
  simp only [sum_const, card_univ, nsmul_eq_mul] at high
  exact (not_lt_of_ge (low.trans high)) room

/-- One trajectory simultaneously satisfies the two-sided bounds at
every time and for every tracked variable. A variable that stops changing
contributes zero increments on its later histories. -/
theorem simultaneous_centered_sums [Fintype Q] [Fintype K] [DecidableEq K]
    (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (unitMass : ∑ a, p a = 1)
    (key : ℕ → Ω → K) (past : Q → ℕ → K → ℝ) (Y : Q → ℕ → Ω → ℝ)
    (θ v a : ℝ) (hθ : 0 < θ) (hv : 0 ≤ v) (T : ℕ)
    (start : ∀ q w, past q 0 (key 0 w) = 0)
    (update : ∀ q j, j < T → ∀ w, past q (j+1) (key (j+1) w) = past q j (key j w) + Y q j w)
    (small : ∀ q j, j < T → ∀ w, |θ * Y q j w| ≤ 1)
    (center : ∀ q j, j < T → ∀ k, ∑ w ∈ univ.filter (fun w => key j w = k), p w * Y q j w = 0)
    (second : ∀ q j, j < T → ∀ k, let S := univ.filter (fun w => key j w = k)
      ∑ w ∈ S, p w * (Y q j w)^2 ≤ (∑ w ∈ S, p w) * v)
    (room : Fintype.card (Q × Fin (T+1) × Bool) * Real.exp (θ^2*v)^T < Real.exp (θ*a)) :
    ∃ w, 0 < p w ∧ ∀ q j, j ≤ T → |past q j (key j w)| < a := by
  let Z (test : Q × Fin (T+1) × Bool) (w : Ω) :=
    let z := past test.1 test.2.1 (key test.2.1 w)
    if test.2.2 then z else -z
  have moments (test : Q × Fin (T+1) × Bool) :
      ∑ w, p w * Real.exp (θ * Z test w) ≤ Real.exp (θ^2*v)^T := by
    obtain ⟨q,j,b⟩ := test
    let s := if b then θ else -θ
    have small' (i : ℕ) (hi : i < T) (w : Ω) : |s * Y q i w| ≤ 1 := by
      cases b <;> simpa [s] using small q i hi w
    have bound := history_moment p hp unitMass key (past q) (Y q) s v T (start q)
      (update q) small' (center q) (second q) j (by omega)
    have same : s^2 = θ^2 := by cases b <;> simp [s]
    rw [same] at bound
    have upto : (j : ℕ) ≤ T := by omega
    have monotone := pow_le_pow_right₀
      (Real.one_le_exp_iff.mpr (mul_nonneg (sq_nonneg θ) hv)) upto
    have bnd := bound.trans monotone
    cases b <;> simpa [Z,s] using bnd
  obtain ⟨w,pos,all⟩ := common_outcome p Z θ a _ hp unitMass hθ moments room
  refine ⟨w,pos,?_⟩
  intro q j hj
  let i : Fin (T+1) := ⟨j,by omega⟩
  have plus : past q j (key j w) < a := all (q,i,true)
  have minus : -(past q j (key j w)) < a := all (q,i,false)
  exact abs_lt.mpr ⟨by linarith, plus⟩

end Overfull.PackingError
