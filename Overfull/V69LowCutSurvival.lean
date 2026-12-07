import Overfull.V69LowCutDensity

/-! Counting the cuts surviving one contraction in Lemma 13.2. Summing
over physical edges gives the finite averaging argument without a
probability-space construction. -/

namespace Overfull.V69.LowCut

open Finset Overfull.V64 Overfull.V64.Multigraph
open scoped Classical

variable {V E W : Type*} [Fintype V] [Fintype E] [Fintype W]
variable (G : Multigraph V E) (π : V → W)

def Coherent (X : Finset V) : Prop := ∀ u v, π u = π v → (u ∈ X ↔ v ∈ X)

noncomputable def survivors (C : Finset (Finset V)) (e : E) :=
  C.filter (fun X => ¬G.Crosses X e)

omit [Fintype V] [Fintype W] in
private theorem loss_budget {D : ℕ} (C : Finset (Finset V))
    (small : ∀ X ∈ C, (G.boundaryEdges X).card ≤ D) :
    (∑ e : G.SurvivingEdge π, (C.filter (fun X => G.Crosses X e.val)).card) ≤ C.card*D := by
  calc
    _ = ∑ e : G.SurvivingEdge π, ∑ X ∈ C, if G.Crosses X e.val then 1 else 0 := by
      simp
    _ = ∑ X ∈ C, ∑ e : G.SurvivingEdge π, if G.Crosses X e.val then 1 else 0 := sum_comm
    _ ≤ ∑ _X ∈ C, D := by
      apply sum_le_sum
      intro X hx
      rw [← card_filter]
      apply le_trans _ (small X hx)
      exact card_le_card_of_injOn Subtype.val
        (fun e he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩)
        (fun _ _ _ _ eq => Subtype.ext eq)
    _ = _ := by simp

theorem surviving_contraction {D r : ℕ} (hyp : Hypotheses G D r) (pos : 0 < D)
    (surj : Function.Surjective π) (many : 8 ≤ Fintype.card W)
    (C : Finset (Finset V)) (small : ∀ X ∈ C, (G.boundaryEdges X).card ≤ D) :
    ∃ e : G.SurvivingEdge π, (Fintype.card W-7)*C.card ≤
      (Fintype.card W-5)*(survivors G C e.val).card := by
  let L := Fintype.card (G.SurvivingEdge π)
  let t := Fintype.card W
  let loss (e : G.SurvivingEdge π) := (C.filter (fun X => G.Crosses X e.val)).card
  have density : (t-5)*D ≤ 2*L := contraction_density G π hyp surj
  have lpos : 0 < L := by
    have := Nat.mul_pos (by dsimp [t]; omega : 0 < t-5) pos
    omega
  have enon : (univ : Finset (G.SurvivingEdge π)).Nonempty :=
    univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp lpos)
  obtain ⟨e,_,least⟩ := exists_min_image univ loss enon
  have avg : L * loss e ≤ C.card*D := calc
    _ = ∑ _f : G.SurvivingEdge π, loss e := by simp [L]
    _ ≤ ∑ f, loss f := sum_le_sum (fun f hf => least f hf)
    _ ≤ _ := loss_budget G π C small
  have cancel : ((t-5)*loss e)*D ≤ (2*C.card)*D := calc
    _ = ((t-5)*D)*loss e := Nat.mul_right_comm ..
    _ ≤ (2*L)*loss e := Nat.mul_le_mul_right _ density
    _ = 2*(L*loss e) := Nat.mul_assoc ..
    _ ≤ _ := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 avg
  have rate := Nat.le_of_mul_le_mul_right cancel pos
  have split : loss e + (survivors G C e.val).card = C.card := card_filter_add_card_filter_not ..
  have diff : t-5 = (t-7)+2 := by dsimp [t]; omega
  refine ⟨e,?_⟩
  change (t-7)*C.card ≤ (t-5)*(survivors G C e.val).card
  have full : (t-5)*C.card = (t-5)*loss e + (t-5)*(survivors G C e.val).card := by
    rw [← Nat.mul_add,split]
  have high : (t-5)*C.card = (t-7)*C.card + 2*C.card := by rw [diff,Nat.add_mul]
  omega

end Overfull.V69.LowCut
