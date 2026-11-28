import Overfull.CirculationAsymptotics

/-! Uniform order thresholds and integer capacities for the two uses of
the triangle reserve. -/

namespace Overfull.Reserve

theorem eventually_small_power {d t : ℝ} (hd : 0<d) (ht : 0<t) :
    ∃ n : ℕ, 1≤n ∧ ∀ m : ℕ, n≤m → (m:ℝ)^(-d) ≤ t := by
  let y := (1/t)^(1/d)
  refine ⟨max 1 ⌈y⌉₊,le_max_left _ _,?_⟩
  intro m hm
  have mp : (0:ℝ)<m := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hm)
  have threshold : y≤(m:ℝ) :=
    (Nat.le_ceil y).trans (by exact_mod_cast (le_max_right 1 ⌈y⌉₊).trans hm)
  have hp := Real.rpow_le_rpow (by dsimp [y]; positivity : 0≤y) threshold hd.le
  dsimp only [y] at hp
  rw [← Real.rpow_mul (by positivity),one_div_mul_cancel hd.ne',Real.rpow_one] at hp
  rw [Real.rpow_neg mp.le,inv_le_comm₀ (Real.rpow_pos_of_pos mp _) ht]
  simpa [one_div] using hp

/-- Select the integer tip capacity before exposing the order in which
targets will be processed. -/
theorem tip_quota {M R t : ℝ} {s r : ℕ} (M0 : 0≤M) (r0 : 0≤R) (t0 : 0<t)
    (size : (s:ℝ)≤M*R) (degree : (r:ℝ)≤R)
    (slack : 4*R+4*(4*M*R/t+2) < 3*t/4) :
    ∃ q : ℕ, 0<q ∧ (q:ℝ)≤4*M*R/t+2 ∧ ((s/q+4*r+4*q:ℕ):ℝ)<t := by
  let q := ⌈4*M*R/t⌉₊+1
  have qp : 0<q := Nat.succ_pos _
  have qr : 0<(q:ℝ) := by exact_mod_cast qp
  have qq : 4*M*R/t ≤ (q:ℝ) := (Nat.le_ceil _).trans (by dsimp [q]; push_cast; linarith)
  have qu : (q:ℝ) ≤ 4*M*R/t+2 := by
    dsimp only [q]
    push_cast
    linarith only [Nat.ceil_lt_add_one (by positivity : 0≤4*M*R/t)]
  have sq : ((s/q:ℕ):ℝ)*q ≤ (s:ℝ) := by exact_mod_cast Nat.div_mul_le_self s q
  have prod := (div_le_iff₀ t0).mp qq
  have sdiv : ((s/q:ℕ):ℝ) ≤ t/4 := by
    apply le_of_mul_le_mul_right _ qr
    nlinarith only [sq,size,prod]
  refine ⟨q,qp,qu,?_⟩
  push_cast
  linarith only [sdiv,degree,qu,slack]

/-- With m^(-α) sampling, the balanced reserve takes at most K p m
incidences per vertex. K depends only on the triangle density. -/
theorem initial_quota {b α : ℝ} (hb : 0<b) (ha : 0<α) (ha' : α≤1/4) :
    ∃ K : ℝ, 0<K ∧ ∃ n : ℕ, 1≤n ∧ ∀ m : ℕ, n≤m →
      let p := (m:ℝ)^(-α)
      ∀ s r : ℕ, (s:ℝ) ≤ 4*m*(4*p*m) → (r:ℝ)≤4*p*m →
        ∃ q : ℕ, 0<q ∧ ((s/q+4*r+4*q:ℕ):ℝ)<b*m ∧ ((3*(r+q):ℕ):ℝ) ≤ K*p*m := by
  let B := 64/b+2
  let L := 16+4*B
  have Bp : 0<B := by dsimp [B]; positivity
  have Lp : 0<L := by dsimp [L]; positivity
  obtain ⟨n,np,hsmall⟩ := eventually_small_power ha (show 0<b/(2*L) by positivity)
  refine ⟨3*(4+B),by positivity,n,np,?_⟩
  intro m hm p s r hs hr
  have one : (1:ℝ)≤m := by exact_mod_cast np.trans hm
  have mp : (0:ℝ)<m := by linarith
  have pp : 0<p := Real.rpow_pos_of_pos mp _
  have pm : 1≤p*m := by
    change 1≤(m:ℝ)^(-α)*m
    calc
      _ ≤ (m:ℝ)^(-α+1) := Real.one_le_rpow one (by linarith)
      _ = _ := by rw [Real.rpow_add mp,Real.rpow_one]
  have qs : 4*(4*(m:ℝ))*(4*p*m)/(b*m)+2 ≤ B*(p*m) := by
    calc
      _ = 64/b*(p*m)+2 := by field_simp; ring
      _ ≤ _ := by dsimp only [B]; linarith only [pm]
  have ps := (le_div_iff₀ (by positivity : 0<2*L)).mp (hsmall m hm)
  have half : L*(p*m) ≤ b*m/2 := by nlinarith only [mul_le_mul_of_nonneg_right ps mp.le]
  have slack : 4*(4*p*m)+4*(4*(4*(m:ℝ))*(4*p*m)/(b*m)+2) < 3*(b*m)/4 := by
    dsimp only [L] at half
    nlinarith only [qs,half,mul_pos hb mp]
  obtain ⟨q,qp,qmax,room⟩ := tip_quota (by positivity) (by positivity) (mul_pos hb mp) hs hr slack
  refine ⟨q,qp,room,?_⟩
  push_cast
  nlinarith only [hr,qmax.trans qs]

end Overfull.Reserve
