import Overfull.PackingStep

/-! Explicit conditional drift of the two tracked deviations from s² in
the triangle-removal process. N is the initial number of edges and Ns the
current number. The change of the survival parameter is exactly 3/N. -/

namespace Overfull.TriangleRemoval

theorem edge_estimate {s N ε u c μ : ℝ} (hs : 0 < s) (hN : 0 < N) (hc : 0 ≤ c)
    (smallC : c ≤ s^2) (smallE : ε ≤ s^2/2) (close : |u-s^2| ≤ ε)
    (drift : |μ - 2*(3/(N*s))*u| ≤
      (2*(12*ε/(N*s*s^2))+6*c/(N*s*s^2))*u) :
    |μ - (s^2-(s-3/N)^2)| ≤ (42*ε+9*c)/(N*s) + 9/N^2 ∧ μ ≤ 36*s/N := by
  have hε := (abs_nonneg _).trans close
  have uhi : u ≤ 3/2*s^2 := by linarith [(abs_le.mp close).2]
  have Ns := mul_pos hN hs
  have s2 : 0 < s^2 := by positivity
  have factor : 0 ≤ 2*(12*ε/(N*s*s^2))+6*c/(N*s*s^2) := by positivity
  have e : |μ - 2*(3/(N*s))*u| ≤ (36*ε+9*c)/(N*s) := calc
    _ ≤ _ := drift
    _ ≤ _ := mul_le_mul_of_nonneg_left uhi factor
    _ = _ := by field_simp; ring
  have extra : |2*(3/(N*s))*u-6*s/N| ≤ 6*ε/(N*s) := by
    have id : 2*(3/(N*s))*u-6*s/N = (6/(N*s))*(u-s^2) := by field_simp; ring
    rw [id, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 6/(N*s))]
    exact (mul_le_mul_of_nonneg_left close (by positivity)).trans_eq (by ring)
  have absolute := (abs_sub_le μ (2*(3/(N*s))*u) (6*s/N)).trans (add_le_add e extra)
  have total : (36*ε+9*c)/(N*s)+6*ε/(N*s) = (42*ε+9*c)/(N*s) := by ring
  rw [total] at absolute
  constructor
  · have t : μ - (s^2-(s-3/N)^2) = (μ-6*s/N)+9/N^2 := by ring
    rw [t]
    apply (abs_add_le ..).trans
    rw [abs_of_nonneg (by positivity : 0 ≤ 9/N^2)]
    exact add_le_add_left absolute _
  · have hi : 42*ε+9*c ≤ 30*s^2 := by linarith
    have gap := (abs_le.mp absolute).2.trans (div_le_div_of_nonneg_right hi Ns.le)
    have calc' : (30*s^2)/(N*s) = 30*s/N := by field_simp
    rw [calc'] at gap
    calc
      μ ≤ 30*s/N+6*s/N := (sub_le_iff_le_add).mp gap
      _ = _ := by ring

/-- Multiplication by s makes the two tracking targets comparable. If
the degree follows the ideal drift exactly, its error at this step is a
multiple of its preceding error, including the quadratic term. -/
theorem vertex_estimate {s N ε f f₀ μ : ℝ} (hs : 0 < s) (hN : 0 < N)
    (next : 3/N ≤ s) (base : f₀ ≤ 1) (smallE : ε ≤ s^2/2)
    (close : |s*f-s^2*f₀| ≤ ε)
    (drift : |μ-3/(N*s)*f| ≤ 12*ε/(N*s*s^2)*f) :
    |(s-3/N)*μ+(3/N)*f-(s^2-(s-3/N)^2)*f₀| ≤ 24*ε/(N*s) ∧ μ ≤ 14/N := by
  have hε := (abs_nonneg _).trans close
  have fact : s*f-s^2*f₀ = s*(f-s*f₀) := by ring
  rw [fact,abs_mul,abs_of_pos hs] at close
  have gap : |f-s*f₀| ≤ ε/s := (le_div_iff₀ hs).mpr (by simpa [mul_comm] using close)
  have hi : f ≤ (3/2)*s := by
    have g := (abs_le.mp gap).2.trans (div_le_div_of_nonneg_right smallE hs.le)
    have sdiv : s^2/2/s = s/2 := by field_simp
    rw [sdiv] at g
    linarith [mul_le_mul_of_nonneg_left base hs.le]
  have err : |μ-3/(N*s)*f| ≤ 18*ε/(N*s^2) := calc
    _ ≤ _ := drift
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by field_simp; ring
  have t : 0 ≤ 3/N := by positivity
  have coeff : 0 ≤ 2*(3/N)-(3/N)^2/s := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hs).mpr
    nlinarith only [mul_le_mul_of_nonneg_left next t, mul_nonneg t hs.le]
  have coeff' : 2*(3/N)-(3/N)^2/s ≤ 6/N := by
    exact (sub_le_self _ (by positivity)).trans_eq (by ring)
  constructor
  · have id : (s-3/N)*μ+(3/N)*f-(s^2-(s-3/N)^2)*f₀ =
        (s-3/N)*(μ-3/(N*s)*f) + (2*(3/N)-(3/N)^2/s)*(f-s*f₀) := by field_simp; ring
    rw [id]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr next),abs_of_nonneg coeff]
    have a := mul_le_mul (show s-3/N ≤ s by linarith) err (abs_nonneg _) hs.le
    have b := mul_le_mul coeff' gap (abs_nonneg _) (by positivity)
    exact (add_le_add a b).trans_eq (by field_simp; ring)
  · have e := (abs_le.mp err).2
    have err' : 18*ε/(N*s^2) ≤ 9/N := by
      apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left smallE (by norm_num : (0:ℝ) ≤ 18))
        (by positivity : 0 ≤ N*s^2)).trans
      exact le_of_eq (by field_simp; ring)
    have main := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 3/(N*s))
    have eval : 3/(N*s)*(3/2*s) = (9/2)/N := by field_simp; ring
    rw [eval] at main
    have : (9/2)/N + 9/N ≤ 14/N := by rw [← add_div]; gcongr; norm_num
    linarith

end Overfull.TriangleRemoval
