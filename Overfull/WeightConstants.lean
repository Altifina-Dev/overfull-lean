import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform quantitative choices for the correction of fractional triangle
weights in Section 5. The error tolerance depends only on the walk length,
walk density, lower degree bound, and minimum relative shore size. -/

namespace Overfull.WeightConstants

/-- Positivity, contraction, and the two margins on limiting weights, from
two dimensionless smallness assumptions. -/
theorem margins {d q K : ℝ} (hd : 0 < d) (hq : 0 ≤ q) (hK : 0 ≤ K)
    (qsmall : q ≤ d/4) (Ksmall : q*K ≤ 1/32) :
    0 < d-q ∧ (q+d*(q/(d-q)))*K ≤ 1/2 ∧
    2*((1+q/(d-q))*K*(q/(d-q))) ≤ 1/d ∧
    1/(d-q)+2*((1+q/(d-q))*K*(q/(d-q))) ≤ 2/d := by
  have pos : 0 < d-q := by linarith
  let R := q/(d-q)
  have Rpos : 0 ≤ R := div_nonneg hq pos.le
  have Req : R*(d-q) = q := div_mul_cancel₀ q pos.ne'
  have Rle : R ≤ 1 := (div_le_one pos).mpr (by linarith)
  have dR : d*R ≤ 2*q := by nlinarith only [Req, mul_nonneg Rpos (show 0 ≤ d-2*q by linarith)]
  have b : 2*((1+R)*K*R)*d ≤ 8*(q*K) := calc
    _ = (1+R) * (d*R) * (2*K) := by ring
    _ ≤ 2 * (2*q) * (2*K) := by gcongr; linarith
    _ = _ := by ring
  have bd : 2*((1+R)*K*R) ≤ (1/2)/d := (le_div_iff₀ hd).mpr (by linarith)
  have initial : 1/(d-q) ≤ (3/2)/d := (div_le_div_iff₀ pos hd).mpr (by linarith)
  refine ⟨pos, ?_, bd.trans (div_le_div_of_nonneg_right (by norm_num) hd.le), ?_⟩
  · change (q+d*R)*K ≤ 1/2
    have := mul_le_mul_of_nonneg_right dR hK
    nlinarith only [this,Ksmall]
  · calc
      1/(d-q)+2*((1+R)*K*R) ≤ (3/2)/d+(1/2)/d := add_le_add initial bd
      _ = 2/d := by ring

/-- Convert the exact congestion constant from counts of walks into a
uniform bound. Both shore orders are at least σm and at most m. -/
theorem walk_constant {m σ β a b : ℝ} (k : ℕ) (hm : 0 < m) (hσ : 0 < σ) (hβ : 0 < β)
    (ha : σ*m ≤ a ∧ a ≤ m) (hb : σ*m ≤ b ∧ b ≤ m) :
    (2/b+1/a) * (((2*k+1 : ℝ)*(a*b)^k)/(β*m^(2*k))) ≤
      (3*(2*k+1 : ℝ)/(σ*β))/m := by
  have lower := mul_pos hσ hm
  have apart : 2/b+1/a ≤ 3/(σ*m) := by
    apply (add_le_add (div_le_div_of_nonneg_left (by norm_num) lower hb.1)
      (div_le_div_of_nonneg_left zero_le_one lower ha.1)).trans
    exact le_of_eq (by ring)
  have prod : (a*b)^k ≤ m^(2*k) := by
    rw [pow_mul, sq]
    exact pow_le_pow_left₀ (mul_nonneg (lower.le.trans ha.1) (lower.le.trans hb.1))
      (mul_le_mul ha.2 hb.2 (lower.le.trans hb.1) hm.le) k
  have denom : 0 < β*m^(2*k) := by positivity
  have ratio : (((2*k+1 : ℝ)*(a*b)^k)/(β*m^(2*k))) ≤ (2*k+1 : ℝ)/β := by
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left prod (by positivity)) denom.le).trans
    exact le_of_eq ((div_eq_div_iff denom.ne' hβ.ne').mpr (by ring))
  have both : 0 ≤ a*b := mul_nonneg (lower.le.trans ha.1) (lower.le.trans hb.1)
  apply (mul_le_mul apart ratio (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

/-- Choose one tolerance before the graph order or either shore order is
known. Two omissions of at most ηm are allowed when palettes intersect. -/
theorem uniform_tolerance (k : ℕ) {s σ β : ℝ} (hs : 0 < s) (hσ : 0 < σ) (hβ : 0 < β) :
    ∃ η : ℝ, 0 < η ∧ ∀ m d a b : ℝ, 0 < m → s*m ≤ d →
      (σ*m ≤ a ∧ a ≤ m) → (σ*m ≤ b ∧ b ≤ m) →
      let K := (2/b+1/a) * (((2*k+1 : ℝ)*(a*b)^k)/(β*m^(2*k)))
      2*(η*m) ≤ d/4 ∧ 2*(η*m)*K ≤ 1/32 := by
  let C := 3*(2*k+1 : ℝ)/(σ*β)
  have hC : 0 < C := by dsimp [C]; positivity
  let η := min (s/8) (1/(64*C))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  refine ⟨η,hη,?_⟩
  intro m d a b hm hdeg ha hb K
  have e₁ : η ≤ s/8 := min_le_left _ _
  have e₂ : η*(64*C) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _ : η ≤ _)
  have hub : K ≤ C/m := walk_constant k hm hσ hβ ha hb
  constructor
  · linarith only [mul_le_mul_of_nonneg_right e₁ hm.le,hdeg]
  · calc
      2*(η*m)*K ≤ 2*(η*m)*(C/m) := mul_le_mul_of_nonneg_left hub (by positivity)
      _ = 2*η*C := by field_simp
      _ ≤ 1/32 := by linarith only [e₂]

end Overfull.WeightConstants
