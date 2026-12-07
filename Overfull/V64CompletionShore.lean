import Overfull.V64SmallShoreDeficiency
import Overfull.V64DetachmentBounds

/-! The tight shore with one new vertex in Lemma 7.2. The color-free
incidence counts are those assigned by the detachment to that vertex. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (G : Multigraph V E)

private theorem round_le {m t n b : ℕ} (ht : 0 < t) (cap : m ≤ b*t)
    (pick : Detachment.Rounds ((m:ℝ)/t) n) : n ≤ b := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have h : (m:ℝ)/t ≤ ↑(b:ℤ) := (div_le_iff₀ ht').2 (by exact_mod_cast cap)
  exact_mod_cast pick.2.trans (Int.ceil_le.mpr h)

private theorem large_label_load {f t n : ℕ} (ht : 8 ≤ t) (hf : 4 ≤ f)
    (pick : Detachment.Rounds ((f:ℝ)/t) n) : 4*n ≤ f := by
  have mult := Nat.mul_le_mul_left (f/4) ht
  have cap : f ≤ f/4*t := by omega
  have bound := round_le (by omega : 0 < t) cap pick
  omega

/-- Under the small-order hypothesis, a tight old shore with one new vertex
has at most one edge from its old part to that vertex. -/
theorem tight_detached_vertex {Δ r t : ℕ} (ht : 256 ≤ t)
    (cap : G.MultiplicityLE r) (bound : ∀ v, G.degree v ≤ Δ)
    (small : r*Fintype.card V < 5*Δ) (large : 320 < Δ) (order : Fintype.card V ≤ 5*t)
    (g : V → ℕ)
    (labels : ∀ v, Detachment.Rounds (((Δ-G.degree v : ℕ):ℝ)/t) (g v))
    (marked : Detachment.Rounds (((∑ v ∈ G.markedVertices Δ, (Δ-G.degree v) : ℕ):ℝ)/t)
      (∑ v ∈ G.markedVertices Δ, g v))
    (low : let B := univ.filter (fun v => v ∉ G.markedVertices Δ ∧ Δ-G.degree v ≤ 3)
      Detachment.Rounds (((∑ v ∈ B, (Δ-G.degree v) : ℕ):ℝ)/t) (∑ v ∈ B, g v))
    (X : Finset V) (tight : G.shorePotential Δ X = 2*∑ v ∈ X, g v) :
    ∑ v ∈ X, g v ≤ 1 := by
  classical
  let M := G.markedVertices Δ
  let B := univ.filter (fun v => v ∉ M ∧ Δ-G.degree v ≤ 3)
  have markBound : ∑ v ∈ M, g v ≤ 1 := round_le (by omega)
    (by simpa using (G.marked_deficiency cap bound small large).trans ht) marked
  have lowDef : ∑ v ∈ B, (Δ-G.degree v) ≤ 15*t := calc
    _ ≤ ∑ _v ∈ B, 3 := sum_le_sum fun v hv => (mem_filter.mp hv).2.2
    _ ≤ 3 * Fintype.card V := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right 3 (card_le_univ B)
    _ ≤ 15*t := by omega
  have lowBound : ∑ v ∈ B, g v ≤ 15 := round_le (by omega) lowDef low
  let gM (v : V) := if v ∈ M then g v else 0
  let gB (v : V) := if v ∈ B then g v else 0
  have restrictedSum (A : Finset V) :
      ∑ v ∈ X, (if v ∈ A then g v else 0) ≤ ∑ v ∈ A, g v := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun _ hx => (mem_filter.mp hx).2) (by simp)
  have point (v : V) : 4*g v ≤ 4*gM v + 4*gB v + (Δ-G.degree v) := by
    by_cases hm : v ∈ M
    · simp [gM,hm]
      omega
    by_cases hb : v ∈ B
    · simp [gB,hb]
      omega
    have heavy : 4 ≤ Δ-G.degree v := by
      simp [B,hm] at hb
      omega
    have load := large_label_load (by omega : 8 ≤ t) heavy (labels v)
    simp [gM,gB,hm,hb,load]
  have sums := sum_le_sum (s := X) (fun v _ => point v)
  simp only [sum_add_distrib,← mul_sum] at sums
  have hm : ∑ v ∈ X, gM v ≤ 1 := (restrictedSum M).trans markBound
  have hb : ∑ v ∈ X, gB v ≤ 15 := (restrictedSum B).trans lowBound
  have defle : ∑ v ∈ X, (Δ-G.degree v) ≤ G.shorePotential Δ X := Nat.le_add_right _ _
  have smallX : G.shorePotential Δ X ≤ 64 := by omega
  have sub : X ⊆ M := fun v hv => mem_filter.mpr ⟨mem_univ _,X,hv,smallX⟩
  exact (sum_le_sum_of_subset_of_nonneg sub (by simp)).trans markBound

end Overfull.V64.Multigraph
