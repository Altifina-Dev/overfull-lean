import Overfull.PhysicalAbsorber

/-! A single canonical choice of the two load caps. Its sublinear estimate
can be made arbitrarily small while the palette tolerance stays fixed. -/
namespace Overfull.PhysicalAbsorber
open Finset

private def Enough (n d d₀ q : ℕ) : Prop := 0<q ∧ d≤q ∧ d₀≤q ∧ 4*n*d≤q*q

private theorem exists_enough (n d d₀ : ℕ) : ∃ q, Enough n d d₀ q := by
  let q := 4*n*d+d+d₀+1
  have pos : 0<q := by dsimp [q]; omega
  refine ⟨q,pos,by dsimp [q]; omega,by dsimp [q]; omega,?_⟩
  have sub : 4*n*d≤q := by dsimp [q]; omega
  exact sub.trans (by simpa using Nat.mul_le_mul_left q (show 1≤q from pos))

/-- The same integer works for every later accuracy request. -/
noncomputable def loadCap (n d d₀ : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_enough n d d₀)

theorem loadCap_pos (n d d₀ : ℕ) : 0<loadCap n d d₀ := by
  classical
  exact (Nat.find_spec (exists_enough n d d₀)).1

private def coeff (l : ℕ) := 19+13*(supportSize l)

def budgetConstant (l : ℕ) :=
  117 + coeff l + (supportSize l+5+10*(1+coeff l)) +
    ((2*l)*(supportSize l+2*(1+coeff l)+10+5*(2*l+2)) +
      (2*l+1)*coeff l+(2*l)*(2*l+1))

theorem finite_budget (l n d d₀ m h : ℕ) :
    let q := loadCap n d d₀
    4*(n*d)/q+72+6+2*trailDegree d₀ d q ≤ budgetConstant l*q ∧
    finalDegree l d₀ d q q≤budgetConstant l*q ∧
    busy l n d q + 5 +10*(h+finalDegree l d₀ d q q)≤budgetConstant l*(h+q) ∧
    walkLoss l m (finalDegree l d₀ d q q) h (busy l n d q)≤budgetConstant l*(h+q)*m^(2*l-1) := by
  classical
  let q := loadCap n d d₀
  obtain ⟨hq,dq,oq,squared⟩ : Enough n d d₀ q := Nat.find_spec (exists_enough n d d₀)
  have small : 4*(n*d)/q≤q := by
    have h := Nat.div_le_div_right squared (c:=q)
    simpa [Nat.mul_assoc,Nat.mul_div_cancel _ hq] using h
  have busyBound : busy l n d q≤supportSize l*q := by
    unfold busy
    calc
      _ ≤ supportSize l*(q*q)/q := by
        apply Nat.div_le_div_right
        apply Nat.mul_le_mul_left
        simpa only [Nat.mul_assoc] using squared
      _ = _ := by rw [←Nat.mul_assoc,Nat.mul_div_cancel _ hq]
  have trail : trailDegree d₀ d q≤19*q := by unfold trailDegree; omega
  have fixed : fixedCharges d q≤12*q := by unfold fixedCharges; omega
  have final : finalDegree l d₀ d q q≤coeff l*q := by
    unfold finalDegree coeff
    calc
      _ ≤ 19*q+supportSize l*(12*q+q) := Nat.add_le_add trail (Nat.mul_le_mul_left _ (Nat.add_le_add_right fixed _))
      _ = _ := by ring
  let K := supportSize l
  let f := coeff l
  let w := h+q
  have qw : q≤w := by dsimp [w]; omega
  have hw : h≤w := by dsimp [w]; omega
  have one : 1≤w := hq.trans_le qw
  have finalW : finalDegree l d₀ d q q≤f*w := final.trans (Nat.mul_le_mul_left _ qw)
  have busyW : busy l n d q≤K*w := busyBound.trans (Nat.mul_le_mul_left _ qw)
  have missing : h+finalDegree l d₀ d q q ≤ (1+f)*w := by
    calc
      _ ≤ w+f*w := Nat.add_le_add hw finalW
      _ = _ := by ring
  have five : 5≤5*w := by simpa using Nat.mul_le_mul_left 5 one
  have ten : 10≤10*w := by simpa using Nat.mul_le_mul_left 10 one
  have localCap : 5*(2*l+2)≤(5*(2*l+2))*w := by simpa using Nat.mul_le_mul_left (5*(2*l+2)) one
  have budgets : 117≤budgetConstant l ∧ f≤budgetConstant l ∧ K+5+10*(1+f)≤budgetConstant l ∧
      (2*l)*(K+2*(1+f)+10+5*(2*l+2))+(2*l+1)*f+(2*l)*(2*l+1)≤budgetConstant l := by
    dsimp only [budgetConstant,K,f]
    omega
  have colorBound := Nat.add_le_add (Nat.add_le_add busyW five) (Nat.mul_le_mul_left 10 missing)
  have headroom : busy l n d q+2*(h+finalDegree l d₀ d q q)+10+5*(2*l+2)≤(K+2*(1+f)+10+5*(2*l+2))*w := by
    calc
      _ ≤ K*w+2*((1+f)*w)+10*w+(5*(2*l+2))*w :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add busyW (Nat.mul_le_mul_left 2 missing)) ten) localCap
      _ = _ := by ring
  have constant : (2*l)*(2*l+1)≤((2*l)*(2*l+1))*w := by simpa using Nat.mul_le_mul_left ((2*l)*(2*l+1)) one
  refine ⟨?_,final.trans (Nat.mul_le_mul_right q budgets.2.1),?_,?_⟩
  · apply LE.le.trans _ (Nat.mul_le_mul_right q budgets.1)
    change 4*(n*d)/q+72+6+2*trailDegree d₀ d q≤117*q
    omega
  · apply LE.le.trans _ (Nat.mul_le_mul_right w budgets.2.2.1)
    calc
      _ ≤ K*w+5*w+10*((1+f)*w) := colorBound
      _ = _ := by ring
  · have sum := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left (2*l) headroom) (Nat.mul_le_mul_left (2*l+1) finalW)) constant
    unfold walkLoss
    calc
      _ = ((2*l)*(busy l n d q+2*(h+finalDegree l d₀ d q q)+10+5*(2*l+2))+
        (2*l+1)*(finalDegree l d₀ d q q)+(2*l)*(2*l+1))*m^(2*l-1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (sum.trans (by
        apply LE.le.trans _ (Nat.mul_le_mul_right w budgets.2.2.2)
        apply le_of_eq
        ring))

/-- The fixed load cap is small at the ambient scale when the formal and
reserve degrees are small. The threshold is explicit in the desired fraction. -/
theorem sublinear_cap {τ : ℝ} (τpos : 0<τ) (m n d d₀ : ℕ) (nsmall : n≤5*m) (large : 1≤τ*m)
    (dsmall : (d:ℝ) ≤ min τ (τ*τ/20)*m) (osmall : (d₀:ℝ) ≤ τ*m) :
    (loadCap n d d₀ : ℝ) ≤ 2*τ*m := by
  classical
  let q := ⌈τ*(m:ℝ)⌉₊
  have low : τ*m ≤ (q:ℝ) := Nat.le_ceil _
  have hi : (q:ℝ) < τ*m+1 := Nat.ceil_lt_add_one (mul_nonneg τpos.le (Nat.cast_nonneg m))
  have dlow := dsmall.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg m))
  have dquad := dsmall.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg m))
  have square : (4:ℝ)*n*d ≤ (q:ℝ)*q := by
    calc
      _ ≤ 4*(5*(m:ℝ))*(τ*τ/20*m) := by
        gcongr
        exact_mod_cast nsmall
      _ = (τ*m)*(τ*m) := by ring
      _ ≤ _ := mul_le_mul low low (by positivity) (by positivity)
  have can : Enough n d d₀ q := ⟨by exact_mod_cast (show (0:ℝ)<q by linarith),
    by exact_mod_cast dlow.trans low,by exact_mod_cast osmall.trans low,by exact_mod_cast square⟩
  have cap : loadCap n d d₀≤q := Nat.find_min' (exists_enough n d d₀) can
  have realCap : (loadCap n d d₀:ℝ)≤q := by exact_mod_cast cap
  linarith

private theorem power_small {a C δ : ℝ} (ha : 0<a) (hc : 0<C) (hd : 0<δ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀≤m → C*(m:ℝ)^(1-a)+1≤δ*m := by
  let s := δ/2
  have hs : 0<s := half_pos hd
  let y := (C/s)^(1/a)
  refine ⟨max 1 (max ⌈y⌉₊ ⌈1/s⌉₊),?_⟩
  intro m hm
  have big := (le_max_left 1 (max ⌈y⌉₊ ⌈1/s⌉₊)).trans hm
  have both := (le_max_right 1 (max ⌈y⌉₊ ⌈1/s⌉₊)).trans hm
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have enough (z : ℝ) (hz : ⌈z⌉₊≤m) : z≤(m:ℝ) := (Nat.le_ceil z).trans (by exact_mod_cast hz)
  have ypow : y^a=C/s := by
    dsimp only [y]
    rw [←Real.rpow_mul (div_pos hc hs).le,one_div_mul_cancel ha.ne',Real.rpow_one]
  have up := Real.rpow_le_rpow (by dsimp only [y]; positivity : 0≤y) (enough y ((le_max_left _ _).trans both)) ha.le
  rw [ypow] at up
  have small := (div_le_iff₀ hs).mp up
  have rest := (div_le_iff₀ hs).mp (enough (1/s) ((le_max_right _ _).trans both))
  have decay : C*(m:ℝ)^(1-a)≤(m:ℝ)*s := calc
    _ ≤ (m^a*s)*(m:ℝ)^(1-a) := mul_le_mul_of_nonneg_right small (Real.rpow_nonneg mp.le _)
    _ = (m^a*(m:ℝ)^(1-a))*s := by ring
    _ = _ := by rw [←Real.rpow_add mp]; simp
  dsimp only [s] at decay rest
  linarith

/-- The old reserve and the formal extension may have unrelated positive
power savings. A palette tolerance is chosen once. For every target degree
fraction, all four inequalities hold eventually for the same loadCap,
independent of that target fraction. -/
theorem uniform_slack (l : ℕ) (hl : 1≤l) {b oldScale C α γ : ℝ}
    (hb : 0<b) (hOld : 0<oldScale) (hC : 0<C) (hα : 0<α) (hγ : 0<γ) :
    ∃ η : ℝ, 0<η ∧ ∀ ε : ℝ, 0<ε → ∃ m₀ : ℕ, 1≤m₀ ∧
      ∀ m n d d₀ h : ℕ, m₀≤m → n≤5*m → (d:ℝ)≤C*(m:ℝ)^(1-γ)+1 →
        (d₀:ℝ)≤oldScale*(m:ℝ)^(1-α) → (h:ℝ)≤η*m →
        let q := loadCap n d d₀
        ((4*(n*d)/q+72+6+2*trailDegree d₀ d q : ℕ):ℝ)<b*m ∧
        ((busy l n d q+5+10*(h+finalDegree l d₀ d q q):ℕ):ℝ)<b*m ∧
        (walkLoss l m (finalDegree l d₀ d q q) h (busy l n d q):ℝ)<b*(m:ℝ)^(2*l) ∧
        (finalDegree l d₀ d q q:ℝ)≤ε*m := by
  let T := (budgetConstant l:ℝ)
  have hp : 0<T := by dsimp [T,budgetConstant]; positivity
  let η := b/(4*T)
  have hη : 0<η := div_pos hb (by positivity)
  have eb : η*(4*T)=b := div_mul_cancel₀ b (by positivity)
  refine ⟨η,hη,?_⟩
  intro ε he
  let τ := min (η/4) (ε/(4*T))
  have τpos : 0<τ := lt_min (by positivity) (by positivity)
  let δ := min τ (τ*τ/20)
  have δpos : 0<δ := lt_min τpos (by positivity)
  obtain ⟨a,old⟩ := power_small hα hOld τpos
  obtain ⟨c,new⟩ := power_small hγ hC δpos
  let threshold := max 1 (max ⌈1/τ⌉₊ (max a c))
  refine ⟨threshold,le_max_left _ _,?_⟩
  intro m n d d₀ h hm nsmall dsmall d₀small hsmall
  have h1 := (le_max_left 1 _).trans hm
  have h2 := (le_max_right 1 _).trans hm
  have clock := (le_max_right ⌈1/τ⌉₊ _).trans h2
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have large : 1≤τ*m := by
    have bound := (Nat.le_ceil (1/τ)).trans (show (⌈1/τ⌉₊:ℝ)≤m by exact_mod_cast (le_max_left ⌈1/τ⌉₊ _).trans h2)
    linarith [(div_le_iff₀ τpos).mp bound]
  have osmall := old m ((le_max_left a c).trans clock)
  let q := loadCap n d d₀
  have qs : (q:ℝ)≤2*τ*m := sublinear_cap τpos m n d d₀ nsmall large (dsmall.trans (new m ((le_max_right a c).trans clock))) (by linarith)
  have τb := min_le_left (η/4) (ε/(4*T))
  have τε := (le_div_iff₀ (show 0<4*T by positivity)).mp (min_le_right (η/4) (ε/(4*T)))
  have qb : (q:ℝ) ≤ η*m := qs.trans (mul_le_mul_of_nonneg_right (by dsimp only [τ]; linarith) mp.le)
  have coeffSmall : 2*T*η < b := by nlinarith [mul_pos hp hη]
  have controlled : T*(h+q) < b*m := by
    calc
      _ ≤ T*(η*m+η*m) := mul_le_mul_of_nonneg_left (add_le_add hsmall qb) hp.le
      _ = (2*T*η)*m := by ring
      _ < _ := mul_lt_mul_of_pos_right coeffSmall mp
  have tight : T*(q:ℝ) ≤ ε*m := by
    calc
      _ ≤ T*(2*τ*m) := mul_le_mul_of_nonneg_left qs hp.le
      _ = (2*τ*T)*m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [τ]; nlinarith [mul_pos τpos hp]) mp.le
  obtain ⟨space,deg,colors,walks⟩ := finite_budget l n d d₀ m h
  have rc : ((budgetConstant l*(h+q):ℕ):ℝ)<b*m := by simpa only [T,Nat.cast_mul,Nat.cast_add] using controlled
  have nr := Nat.mul_le_mul_left (budgetConstant l) (show q≤h+q by omega)
  have rs : ((budgetConstant l*q:ℕ):ℝ)<b*m :=
    (show ((budgetConstant l*q:ℕ):ℝ)≤((budgetConstant l*(h+q):ℕ):ℝ) by exact_mod_cast nr).trans_lt rc
  refine ⟨(show ((4*(n*d)/q+72+6+2*trailDegree d₀ d q:ℕ):ℝ)≤((budgetConstant l*q:ℕ):ℝ) by exact_mod_cast space).trans_lt rs,
    (show ((busy l n d q+5+10*(h+finalDegree l d₀ d q q):ℕ):ℝ)≤((budgetConstant l*(h+q):ℕ):ℝ) by exact_mod_cast colors).trans_lt rc,?_,
    (show (finalDegree l d₀ d q q:ℝ)≤T*q by dsimp only [T,q]; exact_mod_cast deg).trans tight⟩
  calc
    _ ≤ ((budgetConstant l*(h+q):ℕ):ℝ)*(m:ℝ)^(2*l-1) := by exact_mod_cast walks
    _ < (b*m)*(m:ℝ)^(2*l-1) := mul_lt_mul_of_pos_right rc (pow_pos mp _)
    _ = b*((m:ℝ)^(2*l-1)*m) := by ring
    _ = b*(m:ℝ)^(2*l) := by rw [←pow_succ,show (2*l-1)+1=2*l by omega]

end Overfull.PhysicalAbsorber
