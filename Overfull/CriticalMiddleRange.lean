import Overfull.CriticalDegreeInputs

/-! Uniform estimates in the intermediate degree range. In the final
calculation of Cao and Chen's Claim 3.2 one can take k ≥ e⁻³ and split
according to the number of selected neighbours, avoiding cube roots. -/
namespace Overfull.CriticalDischarging

private theorem intermediate_ratio {x p t s : ℝ} (sp : 0<s) (tp : 0≤t)
    (pt : t≤p) (mass : s+p≤x) :
    x/(s+p) ≤ (x-p+t)/(s+t) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr pt) (sub_nonneg.mpr mass)]

private theorem reciprocal_or_square {e d s : ℝ} (ep : 0<e) (d1 : 1<d)
    (sp : 0<s) (cutoff : 1≤e^3*d) :
    1/e ≤ s^2/(d-1)+d/s := by
  by_cases h : s≤e*d
  · have b : 1/e≤d/s := (div_le_div_iff₀ ep sp).mpr (by linarith)
    linarith [div_nonneg (sq_nonneg s) (sub_nonneg.mpr d1.le)]
  · have ed : 0≤e*d := mul_nonneg ep.le (by linarith)
    have sq : (e*d)^2≤s^2 := by nlinarith [mul_self_le_mul_self ed (le_of_not_ge h)]
    have b : 1/e≤s^2/(d-1) := by
      apply (div_le_div_iff₀ ep (sub_pos.mpr d1)).mpr
      have ec := mul_le_mul_of_nonneg_right cutoff (show 0≤d by linarith)
      have es := mul_le_mul_of_nonneg_right sq ep.le
      nlinarith only [ec,es]
    linarith [div_nonneg (show 0≤d by linarith) sp.le]

/-- The charge lower bound from the selected neighbours in Claim 3.2
already exceeds the target at every degree at least e⁻³. Here p counts
the other colours and t counts the additional requests made there. -/
theorem middle_range_bound {e D d p t : ℝ} (ep : 0<e) (d1 : 1<d)
    (tp : 0≤t) (pt : t≤p) (pp : p<d-1) (small : d≤e*D)
    (cutoff : 1≤e^3*d) :
    (1-e)*D ≤ (e*D-p+t)*(d-p-1)^2/(d-p-1+t) + (p+1)*e*D/(d-p-1) := by
  let s := d-p-1
  have sp : 0<s := by dsimp [s]; linarith
  have split : s+p=d-1 := by dsimp [s]; ring
  have rate := intermediate_ratio (x:=e*D) sp tp pt (by linarith)
  rw [split] at rate
  have ratio := reciprocal_or_square (s:=s) ep d1 sp cutoff
  have R := mul_le_mul_of_nonneg_left rate (sq_nonneg s)
  have Q := mul_le_mul_of_nonneg_left ratio (show 0≤e*D by linarith)
  have id : (e*D)*(1/e)=D := by field_simp
  rw [id] at Q
  have deq : d=s+p+1 := by linarith
  have conv : (1-e)*D ≤ s^2*(e*D/(d-1))+(p+1)*e*D/s := by
    have qform : e*D*(s^2/(d-1)+d/s) =
        s^2*(e*D/(d-1))+(p+1)*e*D/s+e*D := by
      rw [show d/s=1+(p+1)/s by field_simp; linarith]
      ring
    rw [qform] at Q
    linarith
  change (1-e)*D ≤ (e*D-p+t)*s^2/(s+t)+(p+1)*e*D/s
  apply conv.trans
  apply add_le_add_left
  convert R using 1; ring

end Overfull.CriticalDischarging
