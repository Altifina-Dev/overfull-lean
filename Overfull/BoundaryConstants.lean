import Overfull.BoundarySelection

/-! A uniform choice of constants in the boundary recolouring. -/

namespace Overfull.BoundaryRecords

private theorem choose_constants (H M : ℕ) (hH : 0 < H) :
    ∃ (α : ℝ) (D : ℕ), 0 < α ∧ α ≤ 1/4 ∧ ∀ d ≥ D,
      8 ≤ d ∧ M ≤ d ∧ 5 ≤ α*d ∧
      ∀ r q b : ℕ, d ≤ r*H → r ≤ 3*q →
        (b : ℝ) ≤ max ((r : ℝ)/100) (10001*α*d) + 500000 + 41*α*d + 1000 →
        2*b < q ∧ 20*b+31 < q := by
  let α : ℝ := 1 / (10000000 * (H : ℝ))
  have h : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have den : 0 < 10000000*(H : ℝ) := by positivity
  have unit : α*(10000000*(H : ℝ))=1 := by
    dsimp [α]
    field_simp
  have pos : 0 < α := one_div_pos.mpr den
  have small : α ≤ 1/4 := by
    change 1/(10000000*(H : ℝ)) ≤ 1/4
    apply (div_le_iff₀ den).mpr
    linarith
  refine ⟨α,max (max 8 M) (100000000*H),pos,small,?_⟩
  intro d hd
  have dH : 100000000*H ≤ d := (le_max_right ..).trans hd
  have dd : (100000000 : ℝ)*H ≤ d := by exact_mod_cast dH
  have times := mul_le_mul_of_nonneg_left dd pos.le
  refine ⟨(le_max_left 8 M).trans ((le_max_left ..).trans hd),
    (le_max_right 8 M).trans ((le_max_left ..).trans hd),by nlinarith,?_⟩
  intro r q b dr rq bb
  have ee : (d : ℝ) ≤ r*H := by exact_mod_cast dr
  have largeR : 100000000 ≤ r := Nat.le_of_mul_le_mul_right (dH.trans dr) hH
  have lR : (100000000 : ℝ) ≤ r := by exact_mod_cast largeR
  have bound : 10000000*(α*d) ≤ r := by
    have hz := mul_le_mul_of_nonneg_left ee pos.le
    have hu := congrArg (fun t : ℝ => t*r) unit
    nlinarith
  have hmax : max ((r : ℝ)/100) (10001*α*d) ≤ (r : ℝ)/100 := by
    apply max_le le_rfl
    nlinarith [mul_nonneg pos.le (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  have rr : (r : ℝ) ≤ 3*q := by exact_mod_cast rq
  have result : (20:ℝ)*b+31 < q := by nlinarith
  have result' : 20*b+31 < q := by exact_mod_cast result
  exact ⟨by omega,result'⟩

/-- Choose the density before the order, labels, retained colours and graph. -/
theorem boundary_constants :
    ∃ (α : ℝ) (D : ℕ), 0 < α ∧ α ≤ 1/4 ∧ ∀ d ≥ D,
      8 ≤ d ∧ 8*moveLoss 500000*(800^500000) ≤ d ∧ 5 ≤ α*d ∧
      ∀ r q b : ℕ, d ≤ r*(4*800^500000) → r ≤ 3*q →
        (b : ℝ) ≤ max ((r : ℝ)/100) (10001*α*d) + 500000 + 41*α*d + 1000 →
        2*b < q ∧ 20*b+31 < q := by
  apply choose_constants
  positivity

end Overfull.BoundaryRecords
