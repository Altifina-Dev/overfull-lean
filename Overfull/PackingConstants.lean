import Overfull.PackingProcess

/-! Uniform choices for all the finite inequalities in the triangle
packing argument. Write m=x⁸ and use x⁴ as the exponential parameter. -/

namespace Overfull.TriangleRemoval
open Finset Overfull.PackingError

private theorem eighth {m : ℝ} (hm : 0 ≤ m) : (m^(1/8 : ℝ))^8 = m := by
  rw [← Real.rpow_natCast,← Real.rpow_mul hm]
  norm_num

private theorem power_floor {x κ : ℝ} (hx : 1 ≤ x) (uk : 8*κ ≤ 1) :
    1/x ≤ (x^8)^(-κ) := by
  have xp : 0 < x := by linarith
  calc
    1/x = x^(-(1:ℝ)) := by rw [Real.rpow_neg xp.le, Real.rpow_one,one_div]
    _ ≤ x^((8:ℝ)* -κ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    _ = _ := by rw [Real.rpow_mul xp.le]; norm_cast

private theorem error_power {x : ℝ} (h : 0 < x) : (x^8)^(-(1/4) : ℝ) = 1/x^2 := by
  rw [← Real.rpow_natCast x 8,← Real.rpow_mul h.le]
  norm_num [Real.rpow_neg h.le,one_div]

private theorem scalar_room {C V x N : ℝ} {T Q : ℕ} (hC : 0 < C) (hV : 0 ≤ V)
    (hx : 18 ≤ x) (margin : Real.log C+V+1 ≤ x) (hN : 0 < N)
    (steps : (T : ℝ) ≤ N) (count : (Q : ℝ) ≤ C*(x^8)^2) :
    (Q:ℝ)*Real.exp (V/N)^T < Real.exp (x^2) := by
  have xp : 0 < x := by linarith
  have hpow : Real.exp (V/N)^T ≤ Real.exp V := by
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    calc
      _ ≤ N*(V/N) := mul_le_mul_of_nonneg_right steps (by positivity)
      _ = _ := by field_simp
  have bound := mul_le_mul count hpow (by positivity) (by positivity)
  apply bound.trans_lt
  rw [← Real.exp_log (show 0 < C*(x^8)^2 by positivity),← Real.exp_add,Real.exp_lt_exp]
  rw [Real.log_mul hC.ne' (by positivity),Real.log_pow,Real.log_pow]
  have hlog := Real.log_le_sub_one_of_pos xp
  norm_num
  nlinarith only [hlog,margin,mul_nonneg (show 0 ≤ x-18 by linarith) xp.le,xp.le]

/-- Uniform weighted triangle packing for linear triples and vertex stars.
The cardinal bound counts the tracked edges and vertices with both signs. -/
theorem weighted_packing (a lam μ C : ℝ) (ha : 0 < a) (hlam : 0 ≤ lam) (hμ : 0 < μ) (hC : 0 < C) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ (m : ℕ), m₀ ≤ m →
    ∀ (E V : Type) [Fintype E] [DecidableEq E] [Nonempty E] [Fintype V]
      (F : Finset (Finset E)) (w : Finset E → ℝ) (stars : V → Finset E),
      a*(m:ℝ)^2 ≤ Fintype.card E → (Fintype.card ((E ⊕ V) × Bool) : ℝ) ≤ C*(m:ℝ)^2 →
      (∀ t ∈ F, t.card = 3) → (∀ t ∈ F, 0 ≤ w t ∧ w t ≤ lam/m) →
      (∀ t ∈ F, ∀ r ∈ F, ∀ {u v : E}, u ≠ v → u ∈ t → u ∈ r → v ∈ t → v ∈ r → t = r) →
      (∀ e, weight F w univ e = 1) → (∀ v, ((stars v).card : ℝ) ≤ μ*m) →
      (∀ v t, t ∈ F → (stars v ∩ t).card ≤ 2) →
      ∃ P ⊆ F, (P : Set (Finset E)).PairwiseDisjoint id ∧
        ∀ v, ((stars v \ P.biUnion id).card : ℝ) ≤ 3*μ*(m:ℝ)^(1-κ) := by
  let K := 42+9*lam
  have hK : 42 ≤ K := by dsimp [K]; linarith
  let κ := 1/(16*(2+K/3))
  have hden : 0 < 2+K/3 := by linarith
  have hk : 0 < κ := by dsimp [κ]; positivity
  have uk : 8*κ ≤ 1 := by dsimp [κ]; field_simp; linarith
  have gap : κ*(2+K/3) < 1/4 := by dsimp [κ]; field_simp; linarith
  let Vc := 108*lam+28/μ
  have hVc : 0 ≤ Vc := by dsimp [Vc]; positivity
  let X := max (max (max 18 (1/a)) (max lam (3*lam+2/μ)))
    (max (K*(8*κ/3+1)) (Real.log C+Vc+1))
  obtain ⟨m₀,h0⟩ := exists_nat_gt (max (max 1 (X^8)) (Real.exp (Real.log 4/(1/4-κ*(2+K/3)))))
  have h0' := (max_le_iff.mp h0.le)
  have h0'' := max_le_iff.mp h0'.1
  refine ⟨κ,hk,m₀,by exact_mod_cast (show (0:ℝ)<m₀ by linarith [h0''.1]),?_⟩
  intro m hm E V _ _ _ _ F w stars dense count three weights linear one degree two
  have hm' : (m₀:ℝ) ≤ m := by exact_mod_cast hm
  have m1 := h0''.1.trans hm'
  have mp : 0 < (m:ℝ) := by linarith
  let x := (m:ℝ)^(1/8:ℝ)
  have xp : 0 < x := Real.rpow_pos_of_pos mp _
  have xm : x^8 = (m:ℝ) := eighth mp.le
  have xscale : X ≤ x := by
    apply le_of_not_gt
    intro lt
    have contra := pow_lt_pow_left₀ lt xp.le (by decide : 8 ≠ 0)
    linarith only [contra,xm,h0''.2,hm']
  obtain ⟨c₁,c₂⟩ := max_le_iff.mp xscale
  obtain ⟨c₃,c₄⟩ := max_le_iff.mp c₁
  obtain ⟨x18,xa⟩ := max_le_iff.mp c₃
  obtain ⟨xl,xjump⟩ := max_le_iff.mp c₄
  obtain ⟨xb,xroom⟩ := max_le_iff.mp c₂
  have x1 : 1 ≤ x := by linarith
  have x_le_m : x ≤ (m:ℝ) := by rw [← xm]; simpa using pow_le_pow_right₀ x1 (by decide : 1 ≤ 8)
  let N : ℝ := Fintype.card E
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have mN : (m:ℝ) ≤ N := by
    apply le_trans _ dense
    have h := (div_le_iff₀ ha).mp (xa.trans x_le_m)
    nlinarith only [mul_le_mul_of_nonneg_right h mp.le]
  have floor := power_floor x1 uk
  rw [xm] at floor
  have mesh : 3/N ≤ (m:ℝ)^(-κ) := by
    apply le_trans _ floor
    rw [div_le_div_iff₀ hN xp]
    have g : x^2 ≤ (m:ℝ) := by rw [← xm]; exact pow_le_pow_right₀ x1 (by decide)
    nlinarith only [g,mN,mul_nonneg (show 0 ≤ x-3 by linarith) xp.le]
  have smallw : lam/(m:ℝ) ≤ ((m:ℝ)^(-κ))^2 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity : 0 ≤ 1/x) floor 2)
    rw [one_div_pow,div_le_div_iff₀ mp (sq_pos_of_pos xp),← xm,one_mul]
    have u := mul_le_mul_of_nonneg_right xl (sq_nonneg x)
    have v := pow_le_pow_right₀ x1 (by decide : 3 ≤ 8)
    nlinarith only [u,v]
  have jump : x^4*(3*(lam/(m:ℝ))+2/(μ*m)) ≤ 1 := by
    rw [← xm]
    have eq : x^4*(3*(lam/x^8)+2/(μ*x^8)) = (3*lam+2/μ)/x^4 := by field_simp
    rw [eq,div_le_one (by positivity)]
    exact xjump.trans (by simpa using pow_le_pow_right₀ x1 (by decide : 1 ≤ 4))
  have budget : K*((κ*Real.log m/3)/m+1/N) ≤ (m:ℝ)^(-(1/4):ℝ) := by
    have logBound : Real.log m ≤ 8*x := by rw [← xm,Real.log_pow]; norm_num; linarith [Real.log_le_sub_one_of_pos xp]
    have invBound := one_div_le_one_div_of_le mp mN
    have left : K*((κ*Real.log m/3)/m+1/N) ≤ K*(8*κ/3+1)*x/m := by
      calc
        _ ≤ K*((κ*(8*x)/3)/m+1/m) := by gcongr
        _ ≤ K*((κ*(8*x)/3)/m+x/m) := by gcongr
        _ = _ := by ring
    apply left.trans
    rw [← xm,error_power xp,div_le_div_iff₀ (by positivity) (by positivity)]
    have u := mul_le_mul_of_nonneg_right xb (by positivity : 0 ≤ x*x^2)
    have v := pow_le_pow_right₀ x1 (by decide : 4 ≤ 8)
    nlinarith only [u,v]
  let T := lastRound N m κ
  have Tsteps : (T:ℝ) ≤ N := by
    have h := (lastRound_survival hN m1 hk.le).1
    have pos := (Real.rpow_pos_of_pos mp (-κ)).trans_le h
    change 0 < 1-3*(T:ℝ)/N at pos
    have t : 3*(T:ℝ)/N < 1 := by linarith
    have := (div_lt_iff₀ hN).mp t
    linarith
  have room := scalar_room (Q := Fintype.card ((E ⊕ V) × Bool)) hC hVc x18 xroom hN Tsteps (by simpa only [xm] using count)
  have θvar : (x^4)^2*((108*(lam/m)+28/(μ*m))/N) = Vc/N := by dsimp [Vc]; rw [← xm]; field_simp
  have target : x^4*(m:ℝ)^(-(1/4):ℝ) = x^2 := by rw [← xm,error_power xp]; field_simp
  apply finite_packing F w stars (N := N) (θ := x^4) rfl m1 hμ hk.le (by positivity)
    (div_nonneg hlam mp.le) hK (by dsimp [K]; field_simp; linarith) gap (h0'.2.trans hm') mesh smallw jump budget
    (by simpa only [θvar,target] using room) three weights linear one degree two

end Overfull.TriangleRemoval
