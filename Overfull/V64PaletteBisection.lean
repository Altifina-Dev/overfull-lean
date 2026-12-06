import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform estimates for the successive palette bisections in §6.
Index a branch by its remaining height: at height `i` the multiplicity
cap is `2^i`, so the root has height `t` and the simple leaf has height zero.
The one-step rounding and walk bounds are inputs from the bisection lemma. -/

namespace Overfull.V64.PaletteBisection

/-- The initial power-of-two cap lies in the interval used by the paper. -/
theorem root_cap {r : ℕ} (hr : 0 < r) :
    2 * r ≤ 2 ^ Nat.clog 2 (2 * r) ∧ 2 ^ Nat.clog 2 (2 * r) < 4 * r := by
  have h : 1 < 2 * r := by omega
  have hpos := Nat.clog_pos (by decide : 1 < 2) h
  have low := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
  refine ⟨Nat.le_pow_clog (by decide) _, ?_⟩
  have eq : (Nat.clog 2 (2 * r)).pred + 1 = Nat.clog 2 (2 * r) := by omega
  calc
    2 ^ Nat.clog 2 (2 * r) = 2 ^ (Nat.clog 2 (2 * r)).pred * 2 := by rw [← pow_succ, eq]
    _ < 4 * r := by omega

/-- The restart height depends only on the heavy-pair fraction. -/
theorem exists_least_restart {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ P : ℕ, 16 ≤ ρ * 2 ^ P ∧ ∀ j : ℕ, 16 ≤ ρ * 2 ^ j → P ≤ j := by
  have exists_height : ∃ j : ℕ, 16 ≤ ρ * 2 ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (16 / ρ) (by norm_num : (1 : ℝ) < 2)
    exact ⟨j, by simpa only [mul_comm] using (div_le_iff₀ hρ).mp hj.le⟩
  exact ⟨Nat.find exists_height, Nat.find_spec exists_height,
    fun _ hj => Nat.find_min' exists_height hj⟩

/-- Exact geometric error after any finite number of halvings with
additive error at most `a` per step. -/
theorem branch_error (x : ℕ → ℝ) {a : ℝ} {t : ℕ}
    (hstep : ∀ i < t, |x i - x (i + 1) / 2| ≤ a) {h : ℕ} (hh : h ≤ t) :
    |x h - (1 / 2 : ℝ) ^ (t - h) * x t| ≤ 2 * a * (1 - (1 / 2 : ℝ) ^ (t - h)) := by
  have atDepth (j : ℕ) (hj : j ≤ t) :
      |x (t - j) - (1 / 2 : ℝ) ^ j * x t| ≤ 2 * a * (1 - (1 / 2 : ℝ) ^ j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have prev := abs_le.mp (ih (by omega))
      have step := abs_le.mp (hstep (t - (j + 1)) (by omega))
      rw [show t - (j + 1) + 1 = t - j by omega] at step
      rw [abs_le, pow_succ]
      constructor <;> nlinarith only [prev.1, prev.2, step.1, step.2]
  simpa only [show t - (t - h) = h by omega] using atDepth (t - h) (by omega)

private theorem scale_cap {h t : ℕ} (hh : h ≤ t) :
    (1 / 2 : ℝ) ^ (t - h) * 2 ^ t = 2 ^ h := by
  calc
    _ = (1 / 2 : ℝ) ^ (t - h) * (2 ^ (t - h) * 2 ^ h) := by
      rw [← pow_add, Nat.sub_add_cancel hh]
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num

/-- With one unit of rounding error, an original heavy pair is positive
and unsaturated at every height whose cap is at least `16 / ρ`. -/
theorem heavy_pair_survives (q : ℕ → ℕ) {r t h : ℕ} {ρ : ℝ}
    (hh : h ≤ t) (hρ : 0 < ρ) (hρone : ρ ≤ 1)
    (htlo : 2 * r ≤ 2 ^ t) (hthi : 2 ^ t < 4 * r)
    (hcap : q t ≤ r) (hheavy : ρ * r ≤ q t) (hlarge : 16 ≤ ρ * 2 ^ h)
    (hstep : ∀ i < t, |(q i : ℝ) - q (i + 1) / 2| ≤ 1) :
    0 < q h ∧ q h < 2 ^ h := by
  let θ := (1 / 2 : ℝ) ^ (t - h)
  have pos : 0 < θ := by dsimp [θ]; positivity
  have scale : θ * (2 : ℝ) ^ t = 2 ^ h := scale_cap hh
  have err := abs_le.mp (branch_error (fun i => (q i : ℝ)) hstep hh)
  change -(2 * 1 * (1 - θ)) ≤ (q h : ℝ) - θ * q t ∧
    (q h : ℝ) - θ * q t ≤ 2 * 1 * (1 - θ) at err
  have lo : (2 : ℝ) * r ≤ 2 ^ t := by exact_mod_cast htlo
  have hi : (2 : ℝ) ^ t < 4 * r := by exact_mod_cast hthi
  have cap : (q t : ℝ) ≤ r := by exact_mod_cast hcap
  have l : ρ * 2 ^ h ≤ 4 * (θ * q t) := by
    rw [← scale]
    have v := mul_le_mul_of_nonneg_left hi.le hρ.le
    have w : ρ * 2 ^ t ≤ 4 * q t := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left w pos.le]
  have u : 2 * (θ * q t) ≤ 2 ^ h := by
    rw [← scale]
    have w : 2 * (q t : ℝ) ≤ 2 ^ t := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left w pos.le]
  have hk : (16 : ℝ) ≤ 2 ^ h := hlarge.trans (by
    simpa using mul_le_mul_of_nonneg_right hρone (by positivity : 0 ≤ (2 : ℝ) ^ h))
  constructor
  · exact_mod_cast (show (0 : ℝ) < q h by linarith)
  · exact_mod_cast (show (q h : ℝ) < 2 ^ h by linarith)

/-- If each omission count is halved with error at most `2*M`, the leaf
omits at most `ε*m/2 + 4*M` colors. In the bisection lemma `M = m^(2/3)`. -/
theorem leaf_omissions (x : ℕ → ℕ) {r t : ℕ} {ε m M : ℝ}
    (hε : 0 ≤ ε) (hm : 0 ≤ m) (hM : 0 ≤ M) (hcap : 2 * r ≤ 2 ^ t)
    (hroot : (x t : ℝ) ≤ ε * r * m)
    (hstep : ∀ i < t, |(x i : ℝ) - x (i + 1) / 2| ≤ 2 * M) :
    (x 0 : ℝ) ≤ ε * m / 2 + 4 * M := by
  let θ := (1 / 2 : ℝ) ^ t
  have pos : 0 ≤ θ := by dsimp [θ]; positivity
  have scale : θ * 2 ^ t = 1 := by simpa [θ] using scale_cap (Nat.zero_le t)
  have cap : (2 : ℝ) * r ≤ 2 ^ t := by exact_mod_cast hcap
  have half : θ * r ≤ 1 / 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left cap pos, scale]
  have upper := (abs_le.mp (branch_error (fun i => (x i : ℝ)) hstep (Nat.zero_le t))).2
  simp only [Nat.sub_zero] at upper
  change (x 0 : ℝ) - θ * x t ≤ 2 * (2 * M) * (1 - θ) at upper
  nlinarith only [upper, mul_le_mul_of_nonneg_left hroot pos,
    mul_le_mul_of_nonneg_right half (mul_nonneg hε hm), mul_nonneg hM pos]

/-- At an internal node the next correction needs positive, unsaturated
pairs. At the simple leaf every positive pair belongs to the graph. -/
def usable {E : Type*} (q : ℕ → E → ℕ) (i : ℕ) (e : E) : Prop :=
  0 < q i e ∧ (i = 0 ∨ q i e < 2 ^ i)

/-- The number of successive losses on any branch is at most `P`, for
`2^P ≥ 16/ρ`. The functional `score` is any monotone walk bound on a
pair support, for example the minimum normalized walk count over admissible
endpoints. The one-step hypothesis only uses the finite list of coefficients
`b * (2^(-(L+1)))^j` for `j < P`. -/
theorem leaf_walk_density {E : Type*} (q : ℕ → E → ℕ) (score : (E → Prop) → ℝ)
    (mono : ∀ {A B : E → Prop}, (∀ e, A e → B e) → score A ≤ score B)
    {r t P L : ℕ} {ρ b : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hρone : ρ ≤ 1) (hb : 0 ≤ b)
    (htlo : 2 * r ≤ 2 ^ t) (hthi : 2 ^ t < 4 * r) (hcut : 16 ≤ ρ * 2 ^ P)
    (hcap : ∀ e, q t e ≤ r) (hheavy : b ≤ score (fun e => ρ * r ≤ q t e))
    (hround : ∀ e i, i < t → |(q i e : ℝ) - q (i + 1) e / 2| ≤ 1)
    (hchild : ∀ i < min t P, let j := min t P - (i + 1)
      b * ((1 / 2 : ℝ) ^ (L + 1)) ^ j ≤ score (usable q (i + 1)) →
      b * ((1 / 2 : ℝ) ^ (L + 1)) ^ (j + 1) ≤ score (usable q i)) :
    b / ((2 : ℝ) ^ P) ^ (L + 1) ≤ score (usable q 0) := by
  let u := min t P
  let σ := (1 / 2 : ℝ) ^ (L + 1)
  have ut : u ≤ t := min_le_left _ _
  have uP : u ≤ P := min_le_right _ _
  have start : b ≤ score (usable q u) := by
    apply hheavy.trans (mono ?_)
    intro e he
    by_cases small : t ≤ P
    · have eq : u = t := min_eq_left small
      have hepos : (0 : ℝ) < q t e :=
        (mul_pos hρ (by exact_mod_cast hr : (0 : ℝ) < r)).trans_le he
      rw [eq]
      exact ⟨by exact_mod_cast hepos, Or.inr ((hcap e).trans_lt (by omega))⟩
    · have eq : u = P := min_eq_right (by omega)
      have ok := heavy_pair_survives (fun i => q i e) ut hρ hρone htlo hthi
        (hcap e) he (by rw [eq]; exact hcut) (hround e)
      exact ⟨ok.1, Or.inr ok.2⟩
  have descend (j : ℕ) (hj : j ≤ u) : b * σ ^ j ≤ score (usable q (u - j)) := by
    induction j with
    | zero => simpa using start
    | succ j ih =>
      have prev := ih (by omega)
      let i := u - (j + 1)
      have h := hchild i (show i < u by dsimp [i]; omega)
      change (b * σ ^ (u - (i + 1)) ≤ score (usable q (i + 1))) →
        b * σ ^ (u - (i + 1) + 1) ≤ score (usable q i) at h
      have age : u - (i + 1) = j := by dsimp [i]; omega
      rw [age] at h
      apply h
      simpa only [show i + 1 = u - j by dsimp [i]; omega] using prev
  have last : b * σ ^ u ≤ score (usable q 0) := by simpa using descend u le_rfl
  have sp : 0 ≤ σ := by dsimp [σ]; positivity
  have so : σ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc
    b / ((2 : ℝ) ^ P) ^ (L + 1) = b * σ ^ P := by
      simp [σ, div_eq_mul_inv, ← pow_mul, Nat.mul_comm]
    _ ≤ b * σ ^ u := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one sp so uP) hb
    _ ≤ _ := last

end Overfull.V64.PaletteBisection
