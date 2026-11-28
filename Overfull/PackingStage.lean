import Overfull.PackingDynamics

/-! One live step of the process, expressed using the signed deviations
actually tracked in the manuscript. The variance and jump bounds have
explicit constants for edge and vertex deviations. -/

namespace Overfull.TriangleRemoval
open Finset
variable {E V : Type*} [DecidableEq E]

noncomputable def deviation (F : Finset (Finset E)) (w : Finset E → ℝ)
    (stars : V → Finset E) (M s : ℝ) (S : Finset E) : E ⊕ V → ℝ
  | .inl e => weight F w S e - s^2
  | .inr v => s*((stars v ∩ S).card/M)-s^2*((stars v).card/M)

private theorem scale_mean (F : Finset (Finset E)) (w : Finset E → ℝ) (S : Finset E)
    (a : ℝ) (f : Finset E → ℝ) : mean F w S (fun t => a*f t) = a*mean F w S f := by
  unfold mean
  simp only [mul_left_comm (w _) a, ← mul_sum]
  ring

private theorem scale_second (F : Finset (Finset E)) (w : Finset E → ℝ) (S : Finset E)
    (a : ℝ) (f : Finset E → ℝ) :
    mean F w S (fun t => (a*f t)^2) = a^2*mean F w S (fun t => (f t)^2) := by
  simp only [mul_pow]
  exact scale_mean F w S _ _

/-- Uniform drift, mean zero, second moment and jump bounds. The vertex
normalization M is μm and the weight cap c is λ/m. -/
theorem stage (F : Finset (Finset E)) (w : Finset E → ℝ) (stars : V → Finset E)
    (S : Finset E) {M s N ε c : ℝ} (hM : 0 < M) (hs : 0 < s) (hs1 : s ≤ 1)
    (hN : 0 < N) (next : 3/N ≤ s) (hc : 0 ≤ c) (hc' : c ≤ s^2)
    (size : (S.card : ℝ) = N*s) (triangles : ∀ t ∈ F, t.card = 3)
    (weights : ∀ t ∈ F, 0 ≤ w t ∧ w t ≤ c)
    (linear : ∀ a ∈ F, ∀ b ∈ F, ∀ {x y : E}, x ≠ y →
      x ∈ a → x ∈ b → y ∈ a → y ∈ b → a = b)
    (degree : ∀ v, ((stars v).card : ℝ) ≤ M)
    (two : ∀ v t, t ∈ F → (stars v ∩ t).card ≤ 2)
    (close : ∀ q, |deviation F w stars M s S q| ≤ ε) (live : ε ≤ s^2/2) :
    0 < total F w S ∧ ∀ q, ∃ B : Finset E → ℝ,
      mean F w S B = 0 ∧ mean F w S (fun t => (B t)^2) ≤ (108*c+28/M)/N ∧
      ∀ t ∈ available F S, |B t| ≤ 3*c+2/M ∧
      |deviation F w stars M (s-3/N) (S \ t) q-deviation F w stars M s S q-B t| ≤
        (42*ε+9*c)/(N*s)+9/N^2 := by
  obtain ⟨pos,edge,vertex⟩ := live_step F w S (mul_pos hN hs) (sq_pos_of_pos hs) hc size
    triangles weights linear (fun e _ => close (.inl e)) live
  refine ⟨pos,?_⟩
  intro q
  have heps := (abs_nonneg _).trans (close q)
  cases q with
  | inl e =>
    let X := fun t => weight F w S e-weight F w (S \ t) e
    let u := mean F w S X
    obtain ⟨dr,cz,var,cap⟩ := edge e
    obtain ⟨err,hi⟩ := edge_estimate hs hN hc hc' live (close (.inl e)) dr
    refine ⟨fun t => (-1)*(X t-u), ?_, ?_, ?_⟩
    · rw [scale_mean,show mean F w S (fun t => X t-u) = 0 from cz,mul_zero]
    · rw [scale_second]
      norm_num only [even_two,Even.neg_pow,one_pow,one_mul]
      have hu : u ≤ 36/N := hi.trans (div_le_div_of_nonneg_right (by linarith) hN.le)
      calc
        _ ≤ 3*c*u := var
        _ ≤ 3*c*(36/N) := mul_le_mul_of_nonneg_left hu (by positivity)
        _ = 108*c/N := by ring
        _ ≤ (108*c+28/M)/N := div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hN.le
    · intro t ht
      constructor
      · simpa only [neg_one_mul,abs_neg] using (cap t ht).trans (le_add_of_nonneg_right (by positivity : 0 ≤ 2/M))
      · have eq : deviation F w stars M (s-3/N) (S \ t) (.inl e)-deviation F w stars M s S (.inl e)-(-1)*(X t-u) =
            -(u-(s^2-(s-3/N)^2)) := by simp only [deviation,X]; ring
        rw [eq,abs_neg]
        exact err
  | inr v =>
    let X := vertexLoss (stars v) S
    let u := mean F w S X
    let f : ℝ := (stars v ∩ S).card/M
    let f₀ : ℝ := (stars v).card/M
    let k := (s-3/N)/M
    have k0 : 0 ≤ k := div_nonneg (sub_nonneg.mpr next) hM.le
    have k1 : k ≤ 1/M := div_le_div_of_nonneg_right (by linarith [div_pos (by norm_num : (0:ℝ)<3) hN]) hM.le
    obtain ⟨dr,cz,var,cap⟩ := vertex (stars v) (two v)
    have dn : |u/M - 3/(N*s)*f| ≤ 12*ε/(N*s*s^2)*f := by
      have h := div_le_div_of_nonneg_right dr hM.le
      rw [← abs_of_pos hM, ← abs_div] at h
      simp only [abs_of_pos hM] at h
      change |u/M - 3/(N*s)*((stars v ∩ S).card/M)| ≤ _
      convert h using 2 <;> dsimp [f,u] <;> ring
    obtain ⟨err,hi⟩ := vertex_estimate hs hN next ((div_le_one hM).mpr (degree v)) live (close (.inr v)) dn
    refine ⟨fun t => (-k)*(X t-u), ?_, ?_, ?_⟩
    · rw [scale_mean,show mean F w S (fun t => X t-u) = 0 from cz,mul_zero]
    · rw [scale_second,neg_sq]
      have hu := (div_le_iff₀ hM).mp hi
      have twoK : k*k ≤ (1/M)*(1/M) := mul_le_mul k1 k1 k0 (by positivity)
      have ue : 0 ≤ u := mean_nonneg F w S (fun t ht => (weights t ht).1) _ (by intros; apply Nat.cast_nonneg)
      calc
        _ ≤ k^2*(2*u) := mul_le_mul_of_nonneg_left var (sq_nonneg _)
        _ ≤ ((1/M)*(1/M))*(2*(14/N*M)) :=
          mul_le_mul (by simpa [sq] using twoK) (by linarith) (by positivity) (by positivity)
        _ = 28/M/N := by field_simp; ring
        _ ≤ _ := by rw [add_div]; linarith [show 0 ≤ 108*c/N by positivity]
    · intro t ht
      constructor
      · rw [abs_mul,abs_neg,abs_of_nonneg k0]
        calc
          _ ≤ (1/M)*2 := mul_le_mul k1 (cap t ht) (abs_nonneg _) (by positivity)
          _ = 2/M := by ring
          _ ≤ _ := le_add_of_nonneg_left (by positivity)
      · have dc := degree_change (stars v) S t
        change ((stars v ∩ S).card : ℝ) - ((stars v ∩ (S \ t)).card : ℝ) = X t at dc
        have eq : deviation F w stars M (s-3/N) (S \ t) (.inr v)-deviation F w stars M s S (.inr v)-(-k)*(X t-u) =
            -((s-3/N)*(u/M)+(3/N)*f-(s^2-(s-3/N)^2)*f₀) := by
          simp only [deviation,k,f,f₀]
          rw [← dc]
          ring
        rw [eq,abs_neg]
        exact err.trans ((div_le_div_of_nonneg_right (by linarith : 24*ε ≤ 42*ε+9*c)
          (mul_pos hN hs).le).trans (le_add_of_nonneg_right (by positivity)))

end Overfull.TriangleRemoval
