import Overfull.PackingTrajectory
import Overfull.PackingDynamics

/-! A single trajectory realizing the two-sided martingale estimates on
every prefix, using only positive-weight transitions of the prescribed rule. -/

namespace Overfull.PackingError
open Finset
variable {I Q X : Type*} [Fintype Q]

/-- The stopping rule may freeze all increments and retain one dummy action.
The probability estimate is uniform in the preceding choices. -/
theorem bounded_trajectory (A : X → Finset I) (p : X → I → ℝ) (step : X → I → X)
    (B : X → Q → I → ℝ) (x₀ : X) {θ v a : ℝ} (T : ℕ) (hθ : 0 < θ) (hv : 0 ≤ v)
    (room : Fintype.card (Q × Bool)*Real.exp (θ^2*v)^T < Real.exp (θ*a))
    (hp : ∀ x i, i ∈ A x → 0 ≤ p x i) (mass : ∀ x, 0 < ∑ i ∈ A x, p x i)
    (small : ∀ x q i, i ∈ A x → |θ*B x q i| ≤ 1)
    (center : ∀ x q, ∑ i ∈ A x, p x i*B x q i = 0)
    (second : ∀ x q, ∑ i ∈ A x, p x i*(B x q i)^2 ≤ (∑ i ∈ A x, p x i)*v) :
    ∃ (x : ℕ → X) (action : ℕ → I), x 0 = x₀ ∧
      (∀ t, action t ∈ A (x t) ∧ 0 < p (x t) (action t) ∧ x (t+1) = step (x t) (action t)) ∧
      ∀ q t, t ≤ T → |∑ j ∈ range t, B (x j) q (action j)| < a := by
  let signed (x : X) (q : Q × Bool) (i : I) := if q.2 then B x q.1 i else -B x q.1 i
  have hsmall x (q : Q × Bool) i (hi : i ∈ A x) : |θ*signed x q i| ≤ 1 := by
    obtain ⟨q,b⟩ := q
    cases b <;> simpa [signed] using small x q i hi
  have hz x (q : Q × Bool) : ∑ i ∈ A x, p x i*signed x q i = 0 := by
    obtain ⟨q,b⟩ := q
    cases b <;> simp [signed,center]
  have hv' x (q : Q × Bool) :
      ∑ i ∈ A x, p x i*(signed x q i)^2 ≤ (∑ i ∈ A x, p x i)*v := by
    obtain ⟨q,b⟩ := q
    cases b <;> simpa [signed] using second x q
  obtain ⟨x,z,action,start,zero,next,bound⟩ := trajectory A p step signed x₀ θ v hp mass hsmall hz hv'
  have accumulated (q : Q × Bool) (t : ℕ) : z t q = ∑ j ∈ range t, signed (x j) q (action j) := by
    induction t with
    | zero => simp [zero]
    | succ t ih => rw [(next t).2.2.2 q,ih,sum_range_succ]
  refine ⟨x,action,start,fun t => ⟨(next t).1,(next t).2.1,(next t).2.2.1⟩,?_⟩
  intro q t ht
  have both (b : Bool) : (∑ j ∈ range t, signed (x j) (q,b) (action j)) < a := by
    have up := (bound t (q,b)).trans_lt ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (Real.one_le_exp_iff.mpr (mul_nonneg (sq_nonneg θ) hv)) ht)
      (Nat.cast_nonneg _)).trans_lt room)
    exact (accumulated (q,b) t ▸ (lt_of_mul_lt_mul_left (Real.exp_lt_exp.mp up) hθ.le))
  exact abs_lt.mpr ⟨by simpa [signed] using neg_lt_neg (both false),
    by simpa [signed] using both true⟩

/-- At any prefix where all earlier errors obey the live bound, apply the
drift recurrence on that prefix. Induction then proves that the stop caused
by excessive error cannot occur. -/
theorem stopped_tracking (A : X → Finset I) (p : X → I → ℝ) (step : X → I → X)
    (B : X → Q → I → ℝ) (x₀ : X) (Z : ℕ → X → Q → ℝ) (ε : ℕ → X → ℝ)
    (m κ N K θ variance : ℝ) (T : ℕ) (hN : 0 < N) (hK : 0 ≤ K)
    (hθ : 0 < θ) (hv : 0 ≤ variance) (gap : κ*(2+K/3) < 1/4)
    (large : Real.exp (Real.log 4/(1/4-κ*(2+K/3))) ≤ m)
    (survive : ∀ j ≤ T, m^(-κ) ≤ survival N j) (steps : (T : ℝ) ≤ N)
    (budget : K*((κ*Real.log m/3)/m+1/N) ≤ m^(-(1/4) : ℝ))
    (room : Fintype.card (Q × Bool)*Real.exp (θ^2*variance)^T < Real.exp (θ*m^(-(1/4) : ℝ)))
    (hp : ∀ x i, i ∈ A x → 0 ≤ p x i) (mass : ∀ x, 0 < ∑ i ∈ A x, p x i)
    (small : ∀ x q i, i ∈ A x → |θ*B x q i| ≤ 1)
    (center : ∀ x q, ∑ i ∈ A x, p x i*B x q i = 0)
    (second : ∀ x q, ∑ i ∈ A x, p x i*(B x q i)^2 ≤ (∑ i ∈ A x, p x i)*variance)
    (initial : ∀ q, Z 0 x₀ q = 0) (attained : ∀ t x, ∃ q, ε t x = |Z t x q|)
    (valid : ℕ → X → Prop) (startValid : valid 0 x₀)
    (advance : ∀ t < T, ∀ x, valid t x → ε t x ≤ (survival N t)^2/2 →
      ∀ i ∈ A x, 0 < p x i → valid (t+1) (step x i))
    (drift : ∀ t < T, ∀ x, valid t x → ε t x ≤ (survival N t)^2/2 →
      ∀ i ∈ A x, 0 < p x i → ∀ q,
      |Z (t+1) (step x i) q - Z t x q - B x q i| ≤
        K/(N*survival N t)*ε t x + K*(1/(m*N*survival N t)+1/N^2)) :
    ∃ (x : ℕ → X) (action : ℕ → I), x 0 = x₀ ∧
      (∀ t, action t ∈ A (x t) ∧ 0 < p (x t) (action t) ∧ x (t+1) = step (x t) (action t)) ∧
      ∀ t ≤ T, valid t (x t) ∧ ε t (x t) ≤ (survival N t)^2/2 := by
  obtain ⟨x,action,start,next,bounds⟩ := bounded_trajectory A p step B x₀ T hθ hv room hp mass small center second
  refine ⟨x,action,start,next,?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    constructor
    · cases i with
      | zero => rwa [start]
      | succ i =>
        obtain ⟨hvalid,hlive⟩ := ih i (by omega) (by omega)
        rw [(next i).2.2]
        exact advance i (by omega) (x i) hvalid hlive _ (next i).1 (next i).2.1
    apply no_bad_on_outcome m κ N K i (fun q t => Z t (x t) q)
      (fun q t => B (x t) q (action t)) (fun t => ε t (x t)) hN hK gap large
      (fun j hj => survive j (hj.trans hi)) ((Nat.cast_le.mpr hi).trans steps) budget
      (fun q => by rw [start,initial]) (fun t _ => attained t (x t))
      (fun q j hj => (bounds q j (hj.trans hi)).le) _ i le_rfl
    intro q j hj
    rw [(next j).2.2]
    obtain ⟨hvalid,hlive⟩ := ih j hj (hj.le.trans hi)
    exact drift j (hj.trans_le hi) (x j) hvalid hlive _ (next j).1 (next j).2.1 q

end Overfull.PackingError
