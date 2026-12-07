import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Explicit bounds on trail loads, switch loads and the number of busy
vertices. The two greedy choices share the free load threshold. -/

namespace Overfull.V69.Palette.Absorber

noncomputable def gamma (b : ℝ) (L : ℕ) := 100000*(L:ℝ)^3/b
noncomputable def cap (b : ℝ) (L : ℕ) (κ : ℝ) := ⌈gamma b L*κ/(64*L)⌉₊

structure Budget (b η κ : ℝ) (l m d β : ℕ) where
  q : ℕ
  positive : 0<q
  degree : ((d+6*(2*d+(q+β))+(5*(2*l+2)+6)*(2*d+(q+β)+q) : ℕ) : ℝ) ≤
    2*gamma b (2*l+1)*κ
  space : ((4*(5*m*d)/q+18*β+6+2*(d+6*(2*d+(q+β))) : ℕ) : ℝ) < b/4*m
  colors : ∀ h : ℕ, (h:ℝ)≤2*η*m →
    (((5*(2*l+2)+6)*(5*m*d)/q+5+10*(h+(d+6*(2*d+(q+β))+(5*(2*l+2)+6)*(2*d+(q+β)+q))) : ℕ) : ℝ) < b/4*m
  walks : ∀ h : ℕ, (h:ℝ)≤2*η*m →
    let K := 5*(2*l+2)+6
    let final := d+6*(2*d+(q+β))+K*(2*d+(q+β)+q)
    (((2*l)*(K*(5*m*d)/q+2*(h+final)+10+5*(2*l+2))+(2*l+1)*final+(2*l)*(2*l+1) : ℕ) : ℝ) < b/4*m

set_option maxHeartbeats 900000 in
theorem budget {b η κ : ℝ} {l m d β : ℕ} (bp : 0<b) (bcap : b≤1) (hl : 1≤l)
    (eta : η≤b/(100*(2*l+1))) (kpos : 1≤κ) (dcap : (d:ℝ)≤κ) (freq : (β:ℝ)≤κ)
    (small : gamma b (2*l+1)^2*κ≤m) : Nonempty (Budget b η κ l m d β) := by
  let L : ℕ := 2*l+1
  let K := 5*(2*l+2)+6
  let γ := gamma b L
  let τ := γ*κ
  let q := cap b L κ
  let u := d+6*(2*d+(q+β))
  let Z := u+K*(2*d+(q+β)+q)
  have LN : 3≤L := by dsimp [L]; omega
  have LR : (3:ℝ)≤L := by exact_mod_cast LN
  have LP : (0:ℝ)<L := by linarith
  have gp : 0<γ := by dsimp [γ,gamma]; positivity
  have prod : γ*b=100000*(L:ℝ)^3 := by dsimp [γ,gamma]; field_simp
  have gammaLarge : 1000*(L:ℝ)≤γ := by
    have H := mul_le_mul_of_nonneg_left bcap gp.le
    have nonneg : 0≤(L:ℝ)-1 := by linarith
    nlinarith [show 0≤(L:ℝ)*((L:ℝ)-1)*((L:ℝ)+1) by positivity]
  have τpos : 0<τ := mul_pos gp (by linarith)
  have msmall : γ*τ≤m := by change γ*(γ*κ)≤_; simpa [pow_two,mul_assoc,L,γ] using small
  have stream : (L:ℝ)*κ≤τ/1000 := by
    have H := mul_le_mul_of_nonneg_right gammaLarge (show 0≤κ by linarith)
    dsimp [τ]; linarith
  have qLow : τ/(64*(L:ℝ))≤q := Nat.le_ceil _
  have qHigh : (q:ℝ)<τ/(64*(L:ℝ))+1 := Nat.ceil_lt_add_one (by positivity)
  have pq : 0<q := by exact_mod_cast lt_of_lt_of_le (show 0<τ/(64*(L:ℝ)) by positivity) qLow
  have qScaled : τ≤64*(L:ℝ)*q := by nlinarith only [(div_le_iff₀ (by positivity)).mp qLow]
  have qSmall : (L:ℝ)*q ≤ τ/50 := by
    have H : (q:ℝ)-1 < τ/(64*(L:ℝ)) := by linarith
    have t := (lt_div_iff₀ (by positivity)).mp H
    have S := mul_le_mul_of_nonneg_left kpos LP.le
    nlinarith only [t,stream,S]
  have Kcap : K≤9*L := by dsimp [L,K]; omega
  have kR : (K:ℝ)≤9*(L:ℝ) := by exact_mod_cast Kcap
  have dsmall : (L:ℝ)*d ≤ τ/1000 := (mul_le_mul_of_nonneg_left dcap LP.le).trans stream
  have βsmall : (L:ℝ)*β ≤ τ/1000 := (mul_le_mul_of_nonneg_left freq LP.le).trans stream
  have Zu : (u:ℝ) ≤ τ := by
    have L1 : (1:ℝ)≤L := by linarith
    have dd := mul_le_mul_of_nonneg_right L1 (Nat.cast_nonneg d (α := ℝ))
    have qq := mul_le_mul_of_nonneg_right L1 (Nat.cast_nonneg q (α := ℝ))
    have ff := mul_le_mul_of_nonneg_right L1 (Nat.cast_nonneg β (α := ℝ))
    push_cast [u]
    linarith
  have Zcap : (Z:ℝ) ≤ 2*τ := by
    have H := mul_le_mul_of_nonneg_right kR (show 0≤2*(d:ℝ)+(q+β)+q by positivity)
    push_cast [Z]
    nlinarith only [H,Zu,dsmall,βsmall,qSmall,τpos]
  let unit := (m:ℝ)/γ
  have τcap : τ ≤ unit := (le_div_iff₀ gp).mpr (by nlinarith only [msmall])
  have one : 1≤unit := by
    have S := mul_le_mul_of_nonneg_right (show 1≤γ by linarith) (show 0≤κ by linarith)
    dsimp [τ] at τcap; linarith
  have unitPos : 0≤unit := by linarith
  have scale : 100000*(L:ℝ)^3*unit=b*m := by
    rw [←prod]; dsimp [unit]; field_simp
  have busy (a : ℕ) : ((a*(5*m*d)/q : ℕ) : ℝ) ≤ 320*a*(L:ℝ)*unit := by
    have NN := Nat.div_mul_le_self (a*(5*m*d)) q
    have H : ((a*(5*m*d)/q:ℕ):ℝ)*q ≤ (a:ℝ)*(5*m*d) := by exact_mod_cast NN
    have dd := mul_le_mul_of_nonneg_left dcap (show 0≤(a:ℝ)*(5*m) by positivity)
    have S := mul_le_mul_of_nonneg_right qScaled (show 0≤(a:ℝ)*5*unit by positivity)
    have uq : unit*γ=(m:ℝ) := by dsimp [unit]; field_simp
    apply le_of_mul_le_mul_right (a := (q:ℝ)) _ (by exact_mod_cast pq)
    nlinarith only [H,dd,S,show (a:ℝ)*5*unit*τ=(a:ℝ)*(5*m)*κ by dsimp [τ]; linear_combination a*5*κ*uq]
  have smaller (j : ℕ) (jpos : j≤3) : (L:ℝ)^j*unit ≤ (L:ℝ)^3*unit :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) jpos) unitPos
  have v0 := smaller 0 (by decide)
  have v1 := smaller 1 (by decide)
  have v2 := smaller 2 (by decide)
  simp only [pow_zero,one_mul,pow_one] at v0 v1
  have F : (β:ℝ)≤unit := by nlinarith only [freq,stream,LR,τcap,mul_le_mul_of_nonneg_right (by linarith : 1≤(L:ℝ)) (by linarith : 0≤κ)]
  have b4 := busy 4
  have bK := (busy K).trans (show 320*(K:ℝ)*L*unit ≤ 2880*(L:ℝ)^2*unit by
    have H := mul_le_mul_of_nonneg_right kR (show 0≤320*(L:ℝ)*unit by positivity)
    nlinarith only [H])
  have u' := Zu.trans τcap
  have z' : (Z:ℝ)≤2*unit := Zcap.trans (by linarith)
  have bmpos : 0<b*m := by rw [←scale]; positivity
  refine ⟨⟨q,pq,by simpa only [τ,mul_assoc] using Zcap,?_,?_,?_⟩⟩
  · change ((4*(5*m*d)/q+18*β+6+2*u : ℕ):ℝ)<_
    push_cast
    norm_num at b4
    linarith only [b4,scale,v0,v1,one,F,u',bmpos]
  · intro h miss
    change ((K*(5*m*d)/q+5+10*(h+Z) : ℕ):ℝ)<_
    have eta' := (le_div_iff₀ (show 0<100*(2*(l:ℝ)+1) by positivity)).mp eta
    have es : η≤b/100 := by
      by_cases neg : η<0
      · linarith
      · nlinarith [mul_nonneg (le_of_not_gt neg) (Nat.cast_nonneg l (α := ℝ))]
    have hs := mul_le_mul_of_nonneg_right es (Nat.cast_nonneg m (α := ℝ))
    push_cast
    linarith only [bK,scale,v0,v2,one,z',miss,hs,bmpos]
  · intro h miss
    change (((2*l)*(K*(5*m*d)/q+2*(h+Z)+10+5*(2*l+2))+(2*l+1)*Z+(2*l)*(2*l+1) : ℕ):ℝ)<_
    have hb := mul_le_mul_of_nonneg_right bK (le_of_lt LP)
    have hz := mul_le_mul_of_nonneg_left z' LP.le
    have hL : (L:ℝ)=2*l+1 := by dsimp [L]; push_cast; ring
    have eta' := (le_div_iff₀ (show 0<100*(2*(l:ℝ)+1) by positivity)).mp eta
    rw [←hL] at eta'
    have hm := mul_le_mul_of_nonneg_left miss LP.le
    have em := mul_le_mul_of_nonneg_right eta' (Nat.cast_nonneg m (α := ℝ))
    have hsmall : (L:ℝ)*h ≤ b*m/50 := by nlinarith only [em,hm]
    have big : (L:ℝ)^2 ≤ (L:ℝ)^2*unit := by nlinarith only [mul_le_mul_of_nonneg_left one (sq_nonneg (L:ℝ))]
    have ℓ : 2*(l:ℝ)≤L := by linarith
    have poly := mul_le_mul_of_nonneg_right ℓ (show 0≤((K*(5*m*d)/q:ℕ):ℝ)+2*(h+Z)+10+5*((L:ℝ)+1) by positivity)
    have quad := mul_le_mul_of_nonneg_right ℓ LP.le
    push_cast
    rw [show 2*(l:ℝ)+2=(L:ℝ)+1 by linarith,←hL]
    nlinarith only [hb,hz,hsmall,big,v1,v2,scale,poly,quad,LR,bmpos,show (L:ℝ)≤(L:ℝ)^2 by nlinarith]

end Overfull.V69.Palette.Absorber
