import Overfull.V64BernoulliRounding

/-! Uniform order bounds for the probabilistic marking and the greedy
correction. The color count and bundle multiplicity do not enter. -/

namespace Overfull.V64.Marking

open Finset

private theorem sixth_root_eventually (M : ℝ) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀, M < (m:ℝ)^(1/6:ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max M 1)
  have pos : 0 < N := by
    exact_mod_cast (show (0:ℝ) < N by linarith [le_max_right M 1])
  refine ⟨N^6, pow_pos pos _, fun m hm => ?_⟩
  let t := (m:ℝ)^(1/6:ℝ)
  have pow6 : t^6 = m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    norm_num
  have ht : (N:ℝ) ≤ t := by
    by_contra! h
    have small := pow_lt_pow_left₀ h (show 0 ≤ t by dsimp [t]; positivity) (by decide : 6 ≠ 0)
    rw [pow6] at small
    exact (show (N:ℝ)^6 ≤ m by exact_mod_cast hm).not_gt small
  exact ((le_max_left M 1).trans_lt hN).trans_le ht

noncomputable def degreeTolerance (m : ℕ) := (m:ℝ)^(2/3:ℝ)
noncomputable def requestCap (m : ℕ) := ⌈2*degreeTolerance m⌉₊
noncomputable def visitCap (m : ℕ) := ⌈(m:ℝ)^(5/6:ℝ)⌉₊

/-- Every fixed positive tolerance eventually dominates the routing
loss, the repeated-vertex loss and the sum of the failure probabilities. -/
theorem bisection_order (J : ℕ) (Jpos : 0 < J) (ε η : ℝ) (εpos : 0 < ε) (ηpos : 0 < η) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀, 10^21 < m ∧ 0 < visitCap m ∧
      ((J+1).choose 2 : ℝ)/m < ε ∧
      (∀ n ≤ m*requestCap m, (J*((visitCap m+requestCap m)*J) + J*(n*(J+1)/visitCap m) : ℕ) <
        ε*(m:ℝ)) ∧
      4*m*Real.exp (-2*(degreeTolerance m)^2/m) +
        24*(m:ℝ)^2*Real.exp (-2*η^2*m/(J:ℝ)^2) < 1 := by
  let c := 2*η^2/(J:ℝ)^2
  have cp : 0 < c := by dsimp [c]; positivity
  let K := 5*(J:ℝ)^2 + 3*J*(J+1)
  let M := max (10^21:ℝ) (max (((J+1).choose 2 : ℝ)/ε)
    (max (K/ε) (300/c^3)))
  obtain ⟨m₀, h₀, root⟩ := sixth_root_eventually M
  refine ⟨m₀, h₀, fun m hm => ?_⟩
  let t := (m:ℝ)^(1/6:ℝ)
  have huge := root m hm
  change M < t at huge
  have hlarge : (10:ℝ)^21 < t := (le_max_left ..).trans_lt huge
  have t1 : 1 ≤ t := by linarith
  have tt : 0 < t := by linarith
  have six : t^6 = m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    norm_num
  have four : t^4 = degreeTolerance m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    norm_num [degreeTolerance]
  have five : t^5 = (m:ℝ)^(5/6:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    norm_num
  have tlem : t ≤ m := by
    rw [← six]
    simpa using pow_le_pow_right₀ t1 (show 1 ≤ 6 by decide)
  have mlarge : 10^21 < m := by exact_mod_cast hlarge.trans_le tlem
  have hcap : (requestCap m : ℝ) ≤ 3*t^4 := by
    have ceil := Nat.ceil_lt_add_one (show 0 ≤ 2*degreeTolerance m by rw [← four]; positivity)
    change (requestCap m : ℝ) < _ at ceil
    rw [← four] at ceil
    linarith [one_le_pow₀ (n := 4) t1]
  have caplo : t^5 ≤ visitCap m := by rw [five]; exact Nat.le_ceil _
  have caphi : (visitCap m : ℝ) ≤ 2*t^5 := by
    have ceil := Nat.ceil_lt_add_one (show 0 ≤ (m:ℝ)^(5/6:ℝ) by positivity)
    change (visitCap m : ℝ) < _ at ceil
    rw [← five] at ceil
    linarith [one_le_pow₀ (n := 5) t1]
  have cappos : 0 < visitCap m := by exact_mod_cast (pow_pos tt 5).trans_le caplo
  have qbound : ((J+1).choose 2 : ℝ)/ε < t :=
    ((le_max_left ..).trans (le_max_right ..)).trans_lt huge
  have Kbound : K/ε < t :=
    (((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)).trans_lt huge
  have cbound : 300/c^3 < t :=
    (((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)).trans_lt huge
  refine ⟨mlarge, cappos, ?_, ?_, ?_⟩
  · apply (div_lt_iff₀ (by positivity : 0 < (m:ℝ))).mpr
    have lower := (div_lt_iff₀ εpos).mp (qbound.trans_le tlem)
    linarith
  · intro n hn
    have ncap : (n:ℝ) ≤ (m:ℝ)*requestCap m := by exact_mod_cast hn
    have prod : ((n*(J+1)/visitCap m : ℕ):ℝ)*visitCap m ≤ (n:ℝ)*(J+1) := by
      exact_mod_cast Nat.div_mul_le_self (n*(J+1)) (visitCap m)
    have saturated : ((n*(J+1)/visitCap m : ℕ):ℝ) ≤ 3*(J+1)*t^5 := by
      apply le_of_mul_le_mul_right _ (pow_pos tt 5)
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left caplo (Nat.cast_nonneg _)
        _ ≤ _ := prod
        _ ≤ ((m:ℝ)*(3*t^4))*(J+1) := by gcongr; exact ncap.trans (by gcongr)
        _ = _ := by rw [← six]; ring
    have h5 : (requestCap m : ℝ) ≤ 3*t^5 := hcap.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t1 (show 4 ≤ 5 by decide)) (by norm_num))
    have total : ((visitCap m:ℝ)+requestCap m) ≤ 5*t^5 := by linarith
    push_cast
    calc
      _ ≤ (J:ℝ)*(5*t^5*J) + J*(3*(J+1)*t^5) := by gcongr
      _ = K*t^5 := by dsimp [K]; ring
      _ < ε*m := by
        have test := mul_lt_mul_of_pos_right ((div_lt_iff₀ εpos).mp Kbound) (pow_pos tt 5)
        rw [← six]
        nlinarith only [test]
  · have mp : 0 < (m:ℝ) := by positivity
    have firstExp : -2*(degreeTolerance m)^2/m = -(2*t^2) := by
      rw [← four, ← six]
      field_simp
    have secondExp : -2*η^2*m/(J:ℝ)^2 = -(c*m) := by dsimp [c]; ring
    have firstSmall : 4*(m:ℝ)*Real.exp (-(2*t^2)) < 1/2 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
      have series := Real.pow_div_factorial_le_exp (2*t^2) (by positivity) 4
      norm_num at series
      rw [← six]
      have growth := mul_lt_mul_of_pos_right (show 12 < t^2 by nlinarith) (pow_pos tt 6)
      nlinarith only [growth, series]
    have secondSmall : 24*(m:ℝ)^2*Real.exp (-(c*m)) < 1/2 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
      have series := Real.pow_div_factorial_le_exp (c*m) (by positivity) 3
      norm_num at series
      have test := (div_lt_iff₀ (pow_pos cp 3)).mp (cbound.trans_le tlem)
      have growth := mul_lt_mul_of_pos_right test (pow_pos mp 2)
      nlinarith only [series, growth]
    rw [firstExp, secondExp]
    linarith

end Overfull.V64.Marking
