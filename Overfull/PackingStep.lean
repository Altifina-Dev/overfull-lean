import Overfull.TriangleRemoval

/-! Conditional drift and fluctuation bounds for the actual weighted
triangle-removal rule, simultaneously at all edges and vertices. -/

namespace Overfull.TriangleRemoval
open Finset
variable {E : Type*} [DecidableEq E]

theorem mean_nonneg (F : Finset (Finset E)) (w : Finset E → ℝ) (S : Finset E)
    (nonneg : ∀ r ∈ F, 0 ≤ w r) (X : Finset E → ℝ) (hp : ∀ r ∈ available F S, 0 ≤ X r) :
    0 ≤ mean F w S X :=
  div_nonneg (sum_nonneg fun r hr => mul_nonneg (nonneg r (mem_filter.mp hr).1) (hp r hr))
    (sum_nonneg fun r hr => nonneg r (mem_filter.mp hr).1)

/-- Loss in the remaining degree of a vertex with incident edge set A. -/
noncomputable def vertexLoss (A S r : Finset E) : ℝ := ((A ∩ S ∩ r).card : ℝ)

theorem degree_change (A S r : Finset E) :
    ((A ∩ S).card : ℝ) - ((A ∩ (S \ r)).card : ℝ) = vertexLoss A S r := by
  have split := card_sdiff_add_card_inter (A ∩ S) r
  have eq : (A ∩ S) \ r = A ∩ (S \ r) := by ext x; simp [and_assoc]
  rw [eq] at split
  unfold vertexLoss
  exact sub_eq_of_eq_add (by exact_mod_cast (by omega : (A ∩ S).card =
    (A ∩ S ∩ r).card + (A ∩ (S \ r)).card))

theorem vertex_drift (F : Finset (Finset E)) (w : Finset E → ℝ) (S A : Finset E)
    {p δ : ℝ} (singles : ∀ e ∈ S, |mean F w S (fun r => if e ∈ r then 1 else 0)-p| ≤ δ) :
    |mean F w S (vertexLoss A S) - p*(A ∩ S).card| ≤ δ*(A ∩ S).card := by
  have eq (r : Finset E) : vertexLoss A S r = ∑ e ∈ A ∩ S, if e ∈ r then (1 : ℝ) else 0 := by
    unfold vertexLoss
    rw [← sum_filter]
    have h : (A ∩ S).filter (· ∈ r) = A ∩ S ∩ r := by ext; simp [and_assoc]
    simp [h]
  have lin : mean F w S (vertexLoss A S) = ∑ e ∈ A ∩ S, mean F w S (fun r => if e ∈ r then 1 else 0) := by
    unfold mean
    simp_rw [eq,mul_sum]
    rw [sum_comm,div_eq_mul_inv,sum_mul]
    rfl
  rw [lin,mul_comm p,mul_comm δ]
  simp only [← nsmul_eq_mul,← sum_const]
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun e he => singles e (mem_inter.mp he).2))

private theorem centered (F : Finset (Finset E)) (w : Finset E → ℝ) (S : Finset E)
    (nonneg : ∀ r ∈ F, 0 ≤ w r) (mass : 0 < total F w S) (cap : ℝ) (X : Finset E → ℝ)
    (rangeX : ∀ t ∈ available F S, 0 ≤ X t ∧ X t ≤ cap) :
    let μ := mean F w S X
    mean F w S (fun t => X t-μ) = 0 ∧ mean F w S (fun t => (X t-μ)^2) ≤ cap*μ ∧
    ∀ t ∈ available F S, |X t-μ| ≤ cap :=
  centered_decrease F w S cap X (fun a ha => nonneg a (mem_filter.mp ha).1) mass rangeX

/-- The explicit estimates on one live history in Lemma 5.4. Here n is
the current number of edges (Ns in the manuscript), z is s², c is the
maximum triangle weight, and A is the set of host edges at a vertex. -/
theorem live_step (F : Finset (Finset E)) (w : Finset E → ℝ) (S : Finset E)
    {n z ε c : ℝ} (hn : 0 < n) (hz : 0 < z) (hc : 0 ≤ c)
    (size : (S.card : ℝ) = n) (triangles : ∀ t ∈ F, t.card = 3)
    (weights : ∀ t ∈ F, 0 ≤ w t ∧ w t ≤ c)
    (linear : ∀ a ∈ F, ∀ b ∈ F, ∀ {x y : E}, x ≠ y →
      x ∈ a → x ∈ b → y ∈ a → y ∈ b → a = b)
    (close : ∀ e ∈ S, |weight F w S e-z| ≤ ε) (live : ε ≤ z/2) :
    let P := mean F w S
    let δ := 12*ε/(n*z)
    0 < total F w S ∧
    (∀ e, let X := fun t => weight F w S e-weight F w (S \ t) e
      |P X-2*(3/n)*weight F w S e| ≤ (2*δ+6*c/(n*z))*weight F w S e ∧
      P (fun t => X t-P X) = 0 ∧ P (fun t => (X t-P X)^2) ≤ 3*c*P X ∧
      ∀ t ∈ available F S, |X t-P X| ≤ 3*c) ∧
    ∀ A : Finset E, (∀ t ∈ F, (A ∩ t).card ≤ 2) →
      let X := vertexLoss A S
      |P X-(3/n)*(A ∩ S).card| ≤ δ*(A ∩ S).card ∧
      P (fun t => X t-P X) = 0 ∧ P (fun t => (X t-P X)^2) ≤ 2*P X ∧
      ∀ t ∈ available F S, |X t-P X| ≤ 2 := by
  intro P δ
  obtain ⟨lb,mass,singles⟩ := probabilities F w S hn hz size triangles close live
  have pair (a : E) (_ : a ∈ S) (b : E) (_ : b ∈ S) (ne : a ≠ b) :
      let μ := P (fun r => if a ∈ r ∧ b ∈ r then 1 else 0)
      0 ≤ μ ∧ μ ≤ 6*c/(n*z) := by
    refine ⟨mean_nonneg F w S (fun t h => (weights t h).1) _ (by intros; split <;> norm_num),?_⟩
    apply (two_edges F w S linear hc (fun t h => (weights t h).2) mass ne).trans
    apply (div_le_div_of_nonneg_left hc (by positivity) lb).trans
    exact le_of_eq (by ring)
  refine ⟨mass,?_,?_⟩
  · intro e
    refine ⟨loss_drift F w S e (by positivity) triangles (fun t h => (weights t h).1) singles pair,?_⟩
    exact centered F w S (fun t h => (weights t h).1) mass _ _ (fun t ht =>
      loss_bound F w S e (triangles _ (mem_filter.mp ht).1) linear hc weights)
  · intro A graph
    refine ⟨vertex_drift F w S A singles,?_⟩
    apply centered F w S (fun t h => (weights t h).1) mass
    intro t ht
    refine ⟨Nat.cast_nonneg _,?_⟩
    have sub : A ∩ S ∩ t ⊆ A ∩ t := inter_subset_inter_right inter_subset_left
    have bound := (card_le_card sub).trans (graph t (mem_filter.mp ht).1)
    unfold vertexLoss
    exact_mod_cast bound

end Overfull.TriangleRemoval
