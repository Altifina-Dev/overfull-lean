import Overfull.V64SharpSpokes

/-! Crossing bundles of the Petersen graph with a common spoke weight.
The finite calculation here avoids an external classification of tight cuts. -/

namespace Overfull.V64.SharpPetersen

open Finset PetersenWeights

def cutSlots (X : Finset PetersenVertex) : Finset Slot :=
  univ.filter (fun s => decide ((ends s).1 ∈ X) != decide ((ends s).2 ∈ X))

def spokeSlots : Finset Slot := univ.filter (fun s => 10 ≤ s.val)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem finite_cut_bounds : ∀ X : Finset PetersenVertex,
    (0 < X.card → X.card < 10 → 3 ≤ (cutSlots X).card) ∧
    (X.card = 3 ∨ X.card = 5 ∨ X.card = 7 →
      5 ≤ (cutSlots X).card ∧ 1 ≤ ((cutSlots X) ∩ spokeSlots).card) := by
  decide +kernel

private theorem copies_spokes (D : ℕ) (s : Slot) :
    copies (spokeWeights D) s = 1 + (if s ∈ spokeSlots then D-3 else 0) := by
  fin_cases s <;> simp [copies,spokeWeights,spokeSlots,rows]

open scoped Classical

noncomputable def cutLabels {V E : Type*} [Fintype E] (G : Multigraph V E) (X : Finset V) :
    Finset E := univ.filter (G.Crosses X)

theorem spoke_cut_card (D : ℕ) (X : Finset PetersenVertex) :
    (cutLabels (graph (spokeWeights D)) X).card = (cutSlots X).card +
      (D-3)*((cutSlots X) ∩ spokeSlots).card := by
  classical
  let c := spokeWeights D
  let G := graph c
  let S := cutSlots X
  have pair (e : Edge c) : G.Crosses X e ↔ e.1 ∈ S := by
    have eq := G.not_crosses_iff_ends X e
    change ¬G.Crosses X e ↔ ((ends e.1).1 ∈ X ↔ (ends e.1).2 ∈ X) at eq
    by_cases h : (ends e.1).1 ∈ X <;> by_cases k : (ends e.1).2 ∈ X <;>
      simp_all [S,cutSlots]
  have cards : (cutLabels G X).card = ∑ s ∈ S, copies c s := by
    rw [cutLabels,card_filter,Fintype.sum_sigma]
    simp only [pair]
    calc
      _ = ∑ s : Slot, if s ∈ S then copies c s else 0 := by
        apply sum_congr rfl
        intro s _
        by_cases hit : s ∈ S <;> simp [hit]
      _ = _ := by rw [← sum_filter]; simp
  rw [cards]
  change (∑ s ∈ S, copies (spokeWeights D) s) = S.card + (D-3)*(S ∩ spokeSlots).card
  simp_rw [copies_spokes]
  rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_one,← sum_filter]
  have meet : S.filter (· ∈ spokeSlots) = S ∩ spokeSlots := by ext s; simp
  rw [meet,sum_const,smul_eq_mul,Nat.mul_comm]

/-- Every nontrivial cut has at least three physical crossing labels. -/
theorem spoke_cut_at_least_three (D : ℕ) (X : Finset PetersenVertex) (live : 0 < X.card) (proper : X.card < 10) :
    3 ≤ (cutLabels (graph (spokeWeights D)) X).card := by
  rw [spoke_cut_card]
  exact ((finite_cut_bounds X).1 live proper).trans (Nat.le_add_right ..)

/-- For a cut of odd size with no singleton shore, more than D physical
labels cross. Thus a D-edge odd cut has a singleton shore. -/
theorem spoke_odd_cut_large {D : ℕ} (hD : 3 ≤ D) (X : Finset PetersenVertex)
    (size : X.card = 3 ∨ X.card = 5 ∨ X.card = 7) :
    D < (cutLabels (graph (spokeWeights D)) X).card := by
  rw [spoke_cut_card]
  obtain ⟨base,hit⟩ := (finite_cut_bounds X).2 size
  have enough := Nat.mul_le_mul_left (D-3) hit
  rw [Nat.mul_one] at enough
  omega

end Overfull.V64.SharpPetersen
