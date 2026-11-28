import Overfull.PackingConcentration

/-! Choosing one trajectory of a stopped finite process by conditional
expectations. The next action may depend on the entire current state.
The running sums are controlled at every prefix of the same trajectory. -/

namespace Overfull.PackingError
open Finset
variable {I Q X : Type*} [Fintype Q]

noncomputable def potential (θ : ℝ) (z : Q → ℝ) : ℝ :=
  ∑ q, Real.exp (θ*z q)

theorem choose_action (A : Finset I) (p : I → ℝ) (B : Q → I → ℝ)
    (z : Q → ℝ) (θ v : ℝ) (hp : ∀ a ∈ A, 0 ≤ p a) (mass : 0 < ∑ a ∈ A, p a)
    (small : ∀ q a, a ∈ A → |θ*B q a| ≤ 1)
    (center : ∀ q, ∑ a ∈ A, p a*B q a = 0)
    (second : ∀ q, ∑ a ∈ A, p a*(B q a)^2 ≤ (∑ a ∈ A, p a)*v) :
    ∃ a ∈ A, 0 < p a ∧ potential θ (fun q => z q + B q a) ≤
      potential θ z * Real.exp (θ^2*v) := by
  classical
  let T := ∑ a ∈ A, p a
  let M := Real.exp (θ^2*v)
  let W (a : I) := potential θ (fun q => z q+B q a)
  have upper : ∑ a ∈ A, p a*W a ≤ T*(potential θ z*M) := by
    have id (q : Q) (a : I) : p a*Real.exp (θ*(z q+B q a)) =
        Real.exp (θ*z q)*(p a*Real.exp (θ*B q a)) := by rw [mul_add, Real.exp_add]; ring
    calc
      _ = ∑ q, Real.exp (θ*z q)*∑ a ∈ A, p a*Real.exp (θ*B q a) := by
        dsimp only [W,potential]
        simp_rw [mul_sum,id]
        rw [sum_comm]
      _ ≤ ∑ q, Real.exp (θ*z q)*(T*M) := sum_le_sum fun q _ =>
        mul_le_mul_of_nonneg_left (exponential_increment A p (B q) θ v hp (small q) (center q)
          (second q)) (Real.exp_pos _).le
      _ = _ := by rw [← sum_mul]; unfold potential; ring
  by_contra! failed
  obtain ⟨a,ha,positive⟩ : ∃ a ∈ A, 0 < p a := by
    by_contra! zero
    exact (not_le_of_gt mass) ((sum_nonpos fun i hi => zero i hi))
  have compare (i) (hi : i ∈ A) : p i*(potential θ z*M) ≤ p i*W i := by
    rcases (hp i hi).eq_or_lt with h|h
    · simp [← h]
    · exact mul_le_mul_of_nonneg_left (failed i hi h).le h.le
  have strict := sum_lt_sum compare ⟨a,ha,mul_lt_mul_of_pos_left (failed a ha positive) positive⟩
  rw [← sum_mul] at strict
  exact (not_lt_of_ge upper) strict

/-- Under uniform one-step bounds there is a single sequence of admissible
actions whose accumulated deviations obey the exponential bound at every
time. A stopped state may be given one action with zero increment. -/
theorem trajectory (A : X → Finset I) (p : X → I → ℝ) (step : X → I → X)
    (B : X → Q → I → ℝ) (x₀ : X) (θ v : ℝ)
    (hp : ∀ x a, a ∈ A x → 0 ≤ p x a) (mass : ∀ x, 0 < ∑ a ∈ A x, p x a)
    (small : ∀ x q a, a ∈ A x → |θ*B x q a| ≤ 1)
    (center : ∀ x q, ∑ a ∈ A x, p x a*B x q a = 0)
    (second : ∀ x q, ∑ a ∈ A x, p x a*(B x q a)^2 ≤ (∑ a ∈ A x, p x a)*v) :
    ∃ (x : ℕ → X) (z : ℕ → Q → ℝ) (a : ℕ → I),
      x 0 = x₀ ∧ (∀ q, z 0 q = 0) ∧
      (∀ t, a t ∈ A (x t) ∧ 0 < p (x t) (a t) ∧ x (t+1) = step (x t) (a t) ∧
        ∀ q, z (t+1) q = z t q + B (x t) q (a t)) ∧
      ∀ t q, Real.exp (θ*z t q) ≤ (Fintype.card Q : ℝ)*Real.exp (θ^2*v)^t := by
  classical
  choose next inSet positive control using fun x z =>
    choose_action (A x) (p x) (B x) z θ v (hp x) (mass x) (small x) (center x) (second x)
  let run : ℕ → X × (Q → ℝ) := Nat.rec (x₀,fun _ => 0) (fun _ y =>
    let a := next y.1 y.2
    (step y.1 a,fun q => y.2 q + B y.1 q a))
  let a t := next (run t).1 (run t).2
  refine ⟨fun t => (run t).1,fun t => (run t).2,a,rfl,fun _ => rfl,?_,?_⟩
  · intro t
    exact ⟨inSet _ _,positive _ _,rfl,fun _ => rfl⟩
  · have bound (t : ℕ) : potential θ (run t).2 ≤ (Fintype.card Q : ℝ)*Real.exp (θ^2*v)^t := by
      induction t with
      | zero => simp [run,potential]
      | succ t ih =>
        rw [pow_succ,← mul_assoc]
        exact (control (run t).1 (run t).2).trans (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)
    intro t q
    exact (single_le_sum (fun i _ => (Real.exp_pos (θ*(run t).2 i)).le) (mem_univ q)).trans (bound t)

end Overfull.PackingError
