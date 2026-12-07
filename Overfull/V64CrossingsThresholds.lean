import Overfull.V64CrossingsColoring

/-! The choice of `a` and of `Δ/r` (TeX lines 2255–2256, 2265–2267,
2313–2316, 2331–2333, 2365, 2415 and 2427–2428). The final `β`, `θ`, `δ`
have the absolute positive lower bounds `betaMin`, `thetaMin`, `deltaMin`,
and `|W|` has the absolute upper bound `wMax`. Hence there are an absolute
bound `recordMax` on the number of records, an absolute constant `aMax > 0`
and an absolute threshold `ratioMin` such that all conditions "for
sufficiently large `Δ/r`" and "choose `a` so that" of this part of the
proof hold when `a ≤ aMax` and `Δ ≥ ratioMin · r`. -/

namespace Overfull.V64.Crossings

open Finset

/-- "Since `|W|` has an absolute upper bound, this gives an absolute bound
`L` on the number of records" (lines 2331–2333). -/
noncomputable def recordMax : ℕ := recordBound wMax

/-- The absolute constant for `a`: "choose `a` so that `10001a ≤ δ/2`" (line
2265) and "so that `82a ≤ θ`" (lines 2427–2428), "using the absolute lower
bound" on `δ` and on `θ`. -/
noncomputable def aMax : ℝ := min (deltaMin / 20002) (thetaMin / 82)

theorem aMax_pos : 0 < aMax :=
  lt_min (div_pos deltaMin_pos (by norm_num)) (div_pos thetaMin_pos (by norm_num))

/-- The conditions on `a` (lines 2265 and 2427–2428). -/
theorem a_thresholds {a : ℝ} (ha : a ≤ aMax) {β : ℝ} (hβ : betaMin ≤ β) :
    10001 * a ≤ deltaOf β / 2 ∧ 82 * a ≤ thetaOf β := by
  have h1 : a ≤ deltaMin / 20002 := ha.trans (min_le_left _ _)
  have h2 : a ≤ thetaMin / 82 := ha.trans (min_le_right _ _)
  have d := deltaMin_le hβ
  have t := thetaMin_le hβ
  constructor <;> linarith

/-- The real number that `Δ/r` has to exceed. -/
noncomputable def ratioReal : ℝ :=
  100 * (wMax.choose 2 : ℝ) / betaMin + 960000 / deltaMin +
    ((wMax.choose 2 : ℝ) + 15 * wMax * (wMax + 4) / thetaMin) / (365 / 1000 * thetaMin) +
    1 / (3000 * thetaMin) + 2 * (recordMax : ℝ) / thetaMin

/-- The absolute threshold for `Δ/r` in this part of the proof. -/
noncomputable def ratioMin : ℕ := ⌊ratioReal⌋₊ + 1

theorem ratioMin_pos : 0 < ratioMin := Nat.succ_pos _

/-- The conditions "for sufficiently large `Δ/r`" (lines 2255–2256,
2266–2267, 2313–2316, 2365 and 2415). For `Δ ≥ ratioMin · r`, a final
probability `β ≥ betaMin` and a set `W` with `|W| = w ≤ wMax`:
`r·C(w,2)/Δ ≤ β/100`, `480000r ≤ δΔ/2`,
`r·C(w,2)/Δ + 15w(w+4)r/(θΔ) < 0.365θ`, `3000θΔ ≥ 1`, and the number of
records is at most `θΔ/2`. -/
theorem thresholds {D r : ℕ} (hr : 0 < r) (hD : ratioMin * r ≤ D) {β : ℝ}
    (hβ : betaMin ≤ β) {w : ℕ} (hw : w ≤ wMax) :
    (r : ℝ) * (w.choose 2 : ℝ) / D ≤ β / 100 ∧
    480000 * (r : ℝ) ≤ deltaOf β * D / 2 ∧
    (r : ℝ) * (w.choose 2 : ℝ) / D + 15 * w * (w + 4) * r / (thetaOf β * D) <
      365 / 1000 * thetaOf β ∧
    1 ≤ 3000 * thetaOf β * D ∧
    (recordBound w : ℝ) ≤ thetaOf β * D / 2 := by
  have bpos := betaMin_pos
  have tpos := thetaMin_pos
  have dpos := deltaMin_pos
  have tle := thetaMin_le hβ
  have dle := deltaMin_le hβ
  have θpos : 0 < thetaOf β := tpos.trans_le tle
  obtain ⟨b,hb⟩ : ∃ b : ℝ, b = betaMin := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t : ℝ, t = thetaMin := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d : ℝ, d = deltaMin := ⟨_,rfl⟩
  obtain ⟨c₀,hc₀⟩ : ∃ c₀ : ℝ, c₀ = (wMax.choose 2 : ℝ) := ⟨_,rfl⟩
  obtain ⟨w₀,hw₀⟩ : ∃ w₀ : ℝ, w₀ = (wMax : ℝ) := ⟨_,rfl⟩
  obtain ⟨Lm,hLm⟩ : ∃ Lm : ℝ, Lm = (recordMax : ℝ) := ⟨_,rfl⟩
  obtain ⟨θ,hθ⟩ : ∃ θ : ℝ, θ = thetaOf β := ⟨_,rfl⟩
  obtain ⟨δ,hδ⟩ : ∃ δ : ℝ, δ = deltaOf β := ⟨_,rfl⟩
  rw [← hb] at bpos hβ
  rw [← ht,← hθ] at tle
  rw [← ht] at tpos
  rw [← hd,← hδ] at dle
  rw [← hd] at dpos
  rw [← hθ] at θpos ⊢
  rw [← hδ]
  have c₀nn : 0 ≤ c₀ := by
    rw [hc₀]
    exact Nat.cast_nonneg _
  have w₀nn : 0 ≤ w₀ := by
    rw [hw₀]
    exact Nat.cast_nonneg _
  have Lmnn : 0 ≤ Lm := by
    rw [hLm]
    exact Nat.cast_nonneg _
  have cle : (w.choose 2 : ℝ) ≤ c₀ := by
    rw [hc₀]
    exact_mod_cast Nat.choose_le_choose 2 hw
  have cnn : (0 : ℝ) ≤ (w.choose 2 : ℝ) := Nat.cast_nonneg _
  have wle : (w : ℝ) ≤ w₀ := by
    rw [hw₀]
    exact_mod_cast hw
  have wnn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg _
  have Lle : (recordBound w : ℝ) ≤ Lm := by
    rw [hLm]
    exact_mod_cast recordBound_mono hw
  have rone : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have rpos : (0 : ℝ) < r := by linarith
  obtain ⟨A1,hA1⟩ : ∃ A1 : ℝ, A1 = 100 * c₀ / b := ⟨_,rfl⟩
  obtain ⟨A2,hA2⟩ : ∃ A2 : ℝ, A2 = 960000 / d := ⟨_,rfl⟩
  obtain ⟨A3,hA3⟩ : ∃ A3 : ℝ,
      A3 = (c₀ + 15 * w₀ * (w₀ + 4) / t) / (365 / 1000 * t) := ⟨_,rfl⟩
  obtain ⟨A4,hA4⟩ : ∃ A4 : ℝ, A4 = 1 / (3000 * t) := ⟨_,rfl⟩
  obtain ⟨A5,hA5⟩ : ∃ A5 : ℝ, A5 = 2 * Lm / t := ⟨_,rfl⟩
  have A1nn : 0 ≤ A1 := by
    rw [hA1]
    positivity
  have A2nn : 0 ≤ A2 := by
    rw [hA2]
    positivity
  have A3nn : 0 ≤ A3 := by
    rw [hA3]
    positivity
  have A4nn : 0 ≤ A4 := by
    rw [hA4]
    positivity
  have A5nn : 0 ≤ A5 := by
    rw [hA5]
    positivity
  have Kgt : A1 + A2 + A3 + A4 + A5 < (ratioMin : ℝ) := by
    have lt := Nat.lt_floor_add_one ratioReal
    have eq : ratioReal = A1 + A2 + A3 + A4 + A5 := by
      rw [hA1,hA2,hA3,hA4,hA5,hc₀,hw₀,hLm,hb,ht,hd]
      rfl
    have cast : (ratioMin : ℝ) = (⌊ratioReal⌋₊ : ℝ) + 1 := by
      unfold ratioMin
      push_cast
      rfl
    linarith
  have Dreal : (ratioMin : ℝ) * r ≤ D := by exact_mod_cast hD
  have Dpos : (0 : ℝ) < D := by
    have Kpos : (0 : ℝ) < ratioMin := by linarith
    exact lt_of_lt_of_le (mul_pos Kpos rpos) Dreal
  have scale : ∀ A : ℝ, A < (ratioMin : ℝ) → A * r < D := fun A hA =>
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hA rpos) Dreal
  have s1 := scale A1 (by linarith)
  have s2 := scale A2 (by linarith)
  have s3 := scale A3 (by linarith)
  have s4 := scale A4 (by linarith)
  have s5 := scale A5 (by linarith)
  rw [hA1,div_mul_eq_mul_div,div_lt_iff₀ bpos] at s1
  rw [hA2,div_mul_eq_mul_div,div_lt_iff₀ dpos] at s2
  rw [hA3,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at s3
  rw [hA4,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at s4
  rw [hA5,div_mul_eq_mul_div,div_lt_iff₀ tpos] at s5
  have Db : (D : ℝ) * b ≤ D * β := mul_le_mul_of_nonneg_left hβ Dpos.le
  have Dd : (D : ℝ) * d ≤ D * δ := mul_le_mul_of_nonneg_left dle Dpos.le
  have Dt : (D : ℝ) * t ≤ D * θ := mul_le_mul_of_nonneg_left tle Dpos.le
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [div_le_iff₀ Dpos]
    have rc : (r : ℝ) * (w.choose 2 : ℝ) ≤ r * c₀ := mul_le_mul_of_nonneg_left cle rpos.le
    linarith
  · linarith
  · have e : (r : ℝ) * (w.choose 2 : ℝ) / D + 15 * w * (w + 4) * r / (θ * D) =
        ((r : ℝ) * (w.choose 2 : ℝ) + 15 * w * (w + 4) * r / θ) / D := by
      field_simp
    rw [e,div_lt_iff₀ Dpos]
    have rc : (r : ℝ) * (w.choose 2 : ℝ) ≤ r * c₀ := mul_le_mul_of_nonneg_left cle rpos.le
    have num : 15 * (w : ℝ) * (w + 4) * r ≤ 15 * w₀ * (w₀ + 4) * r := by
      have p1 : (w : ℝ) * (w + 4) ≤ w₀ * (w₀ + 4) :=
        mul_le_mul wle (by linarith) (by linarith) w₀nn
      nlinarith
    have frac : 15 * (w : ℝ) * (w + 4) * r / θ ≤ 15 * w₀ * (w₀ + 4) * r / t :=
      (div_le_div_of_nonneg_right num θpos.le).trans
        (div_le_div_of_nonneg_left (by positivity) tpos tle)
    have expand : (c₀ + 15 * w₀ * (w₀ + 4) / t) * r = r * c₀ + 15 * w₀ * (w₀ + 4) * r / t := by
      field_simp
    rw [expand] at s3
    have tθ : (D : ℝ) * (365 / 1000 * t) ≤ 365 / 1000 * θ * D := by linarith
    linarith
  · have h : (r : ℝ) < D * (3000 * t) := by linarith
    linarith
  · have Lr : Lm ≤ Lm * r := by
      have := mul_le_mul_of_nonneg_left rone Lmnn
      linarith
    linarith

end Overfull.V64.Crossings
