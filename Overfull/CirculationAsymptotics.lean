import Overfull.CirculationParameters

/-! Quantitative degree bounds for the padded routing construction. -/

namespace Overfull.FormalCirculation.Parameters

private theorem log2_le {n : ℕ} {x : ℝ} (one : 1≤x) (h : (n:ℝ)≤x) :
    (n.log2:ℝ)*Real.log 2 ≤ Real.log x := by
  by_cases hz : n=0
  · subst n
    simpa using Real.log_nonneg one
  have hp : (0:ℝ)<(2:ℝ)^n.log2 := by positivity
  have bound : (2:ℝ)^n.log2 ≤ x :=
    (show (2:ℝ)^n.log2 ≤ (n:ℝ) by exact_mod_cast Nat.log2_self_le hz).trans h
  simpa [Real.log_pow] using Real.log_le_log hp bound

/-- The same constant works for every vertex and every integer rounding in
the construction. Two binary logarithms are paid for by the slack in the
degree exponent, one for routing and one for pairing. -/
theorem padded_growth {β : ℝ} (hβ : 0<β) :
    ∃ C : ℝ, 0<C ∧ ∀ (m k z : ℕ), 1≤m →
      ((2^k : ℕ):ℝ) ≤ (m:ℝ)^(1-β/2) →
      z ≤ 2000*2^k*(1+k) →
      ((8*(1+z.log2)*z : ℕ):ℝ) ≤ C*(m:ℝ)^(1-β/4) := by
  let δ := β/8
  have dp : 0<δ := by dsimp [δ]; positivity
  let l := Real.log 2
  have lp : 0<l := Real.log_pos (by norm_num)
  let A := 1+1/(δ*l)
  let B := 1+Real.log 4000/l+2/(δ*l)
  have Ap : 0<A := by dsimp [A]; positivity
  have cpos : 0<Real.log 4000 := Real.log_pos (by norm_num)
  have Bp : 0<B := by dsimp [B]; positivity
  refine ⟨8*B*2000*A,by positivity,?_⟩
  intro m k z hm size raw
  have one : (1:ℝ)≤m := by exact_mod_cast hm
  have mp : (0:ℝ)<m := by linarith
  let x := (m:ℝ)^(1-β/2)
  let t := (m:ℝ)^δ
  have t1 : 1≤t := Real.one_le_rpow one dp.le
  have xp : 0≤x := Real.rpow_nonneg mp.le _
  have xm : x≤(m:ℝ) := by
    calc
      _ ≤ (m:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le one (by linarith)
      _ = _ := Real.rpow_one _
  have ml : Real.log (m:ℝ) ≤ t/δ := by
    apply (le_div_iff₀ dp).mpr
    have lt := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos mp δ)
    rw [Real.log_rpow mp] at lt
    dsimp only [t]
    linarith
  have sm : ((2^k:ℕ):ℝ) ≤ m := size.trans xm
  have kl : (k:ℝ)*l ≤ Real.log (m:ℝ) := by
    have h : (2:ℝ)^k ≤ (m:ℝ) := by exact_mod_cast sm
    simpa only [Real.log_pow,l] using Real.log_le_log (by positivity : 0<(2:ℝ)^k) h
  have ks : (1:ℝ)+k ≤ A*t := by
    have h := (le_div_iff₀ lp).mpr (kl.trans ml)
    dsimp only [A]
    calc
      _ ≤ t+(t/δ)/l := add_le_add t1 h
      _ = _ := by field_simp
  have km : (k:ℝ) ≤ m := by
    have h : k ≤ 2^k := Nat.lt_two_pow_self.le
    exact (show (k:ℝ) ≤ ((2^k:ℕ):ℝ) by exact_mod_cast h).trans sm
  have rz : (z:ℝ) ≤ 2000*((2^k:ℕ):ℝ)*(1+k) := by exact_mod_cast raw
  have rz' : (z:ℝ) ≤ 2000*x*(A*t) :=
    rz.trans (mul_le_mul (mul_le_mul_of_nonneg_left size (by norm_num)) ks (by positivity) (by positivity))
  have coarse : (z:ℝ) ≤ 4000*(m:ℝ)^2 := by
    calc
      _ ≤ 2000*(m:ℝ)*(2*m) := rz.trans (mul_le_mul (by linarith only [sm]) (by linarith only [km,one]) (by positivity) (by positivity))
      _ = _ := by ring
  have zl := log2_le (x:=4000*(m:ℝ)^2) (by nlinarith [sq_nonneg ((m:ℝ)-1)]) coarse
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at zl
  norm_num at zl
  have zs : (1:ℝ)+z.log2 ≤ B*t := by
    have h : (z.log2:ℝ) ≤ (Real.log 4000+2*(t/δ))/l :=
      (le_div_iff₀ lp).mpr (by dsimp only [l]; linarith only [zl,ml])
    have mult := mul_le_mul_of_nonneg_left t1 (div_nonneg cpos.le lp.le)
    dsimp only [B]
    calc
      _ ≤ t+(Real.log 4000+2*(t/δ))/l := add_le_add t1 h
      _ = t+Real.log 4000/l+(2/(δ*l))*t := by ring
      _ ≤ t+(Real.log 4000/l)*t+(2/(δ*l))*t := by linarith only [mult]
      _ = _ := by ring
  have powEq : t*x*t=(m:ℝ)^(1-β/4) := by
    dsimp only [t,x,δ]
    rw [← Real.rpow_add mp,← Real.rpow_add mp]
    congr 1
    ring
  push_cast
  calc
    _ ≤ 8*(B*t)*(2000*x*(A*t)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left zs (by norm_num)) rz' (by positivity) (by positivity)
    _ = 8*B*2000*A*(t*x*t) := by ring
    _ = _ := by rw [powEq]

end Overfull.FormalCirculation.Parameters
