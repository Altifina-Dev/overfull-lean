import Overfull.BoundarySwitchChoice
import Overfull.BoundarySwitchWeights

/-! The helper-colour density estimate for a switch edge in §4.2. -/

namespace Overfull.BoundarySwitchChoice

open Finset BoundaryRecords
open scoped Classical

variable {U : Type*} [DecidableEq U] {d : ℕ}

noncomputable def goodPairs (left right badLeft badRight : Finset (Fin d)) :=
  (left \ badLeft) ×ˢ (right \ badRight)

/-- At most 43αd excluded colours on each side cost at most 86αd² ordered
pairs, including the two specified colours in each exclusion list. -/
theorem many_pairs (left right badLeft badRight : Finset (Fin d)) {α : ℝ}
    (l : (badLeft.card:ℝ) ≤ 43*α*d) (r : (badRight.card:ℝ) ≤ 43*α*d) :
    (left.card:ℝ)*right.card-86*α*d^2 ≤ (goodPairs left right badLeft badRight).card := by
  let L := left \ badLeft
  let R := right \ badRight
  have lossLeft : (left.card:ℝ) ≤ L.card+badLeft.card := by
    exact_mod_cast (by
      have eq := card_sdiff_add_card_inter left badLeft
      have less := card_le_card (inter_subset_right (s₁ := left) (s₂ := badLeft))
      dsimp [L]; omega : left.card≤L.card+badLeft.card)
  have lossRight : (right.card:ℝ) ≤ R.card+badRight.card := by
    exact_mod_cast (by
      have eq := card_sdiff_add_card_inter right badRight
      have less := card_le_card (inter_subset_right (s₁ := right) (s₂ := badRight))
      dsimp [R]; omega : right.card≤R.card+badRight.card)
  have leftSize : (left.card:ℝ)≤d := by exact_mod_cast (by simpa using card_le_univ left : left.card≤d)
  have rightSize : (R.card:ℝ)≤d := by exact_mod_cast (by simpa using card_le_univ R : R.card≤d)
  have al : 0≤(left.card:ℝ)-L.card := sub_nonneg.mpr (by exact_mod_cast (card_le_card (sdiff_subset : L⊆left)))
  have ar : 0≤(right.card:ℝ)-R.card := sub_nonneg.mpr (by exact_mod_cast (card_le_card (sdiff_subset : R⊆right)))
  have dr : (right.card:ℝ)-R.card ≤ 43*α*d := by linarith only [r,lossRight]
  have dl : (left.card:ℝ)-L.card ≤ 43*α*d := by linarith only [l,lossLeft]
  rw [goodPairs,card_product,Nat.cast_mul]
  change _ ≤ (L.card:ℝ)*R.card
  nlinarith only [mul_le_mul_of_nonneg_right leftSize ar,mul_le_mul_of_nonneg_right rightSize al,
    mul_le_mul_of_nonneg_left dr (Nat.cast_nonneg d (α:=ℝ)),mul_le_mul_of_nonneg_left dl (Nat.cast_nonneg d (α:=ℝ))]

omit [DecidableEq U] in
/-- The defining strict weight inequality of a switch edge gives enough
successful ordered helper pairs over all centres for the two-centre choice.
A centre with nonpositive surplus need supply no successful pairs. -/
theorem helper_volume (U₀ : Finset U) (weights : U → Fin 5 → ℝ) {α : ℝ} (ha : 0≤α)
    (i j : Fin 5) (edge : (switchGraph U₀ weights α).Adj i j) (positive : 0<d)
    (left right badLeft badRight : U → Finset (Fin d))
    (leftSize : ∀ u∈U₀, (left u).card=weights u i*d)
    (rightSize : ∀ u∈U₀, (right u).card=weights u j*d)
    (leftFew : ∀ u∈U₀, 100*α<weights u i*weights u j → ((badLeft u).card:ℝ)≤43*α*d)
    (rightFew : ∀ u∈U₀, 100*α<weights u i*weights u j → ((badRight u).card:ℝ)≤43*α*d) :
    let success u := if 100*α<weights u i*weights u j then goodPairs (left u) (right u) (badLeft u) (badRight u) else ∅
    3*(Fintype.card (Fin 5))^2*(univ : Finset (Fin d × Fin d)).card < ∑ u∈U₀, (success u).card := by
  intro success
  have dp : (0:ℝ)<d := by exact_mod_cast positive
  have estimate (u) (hu : u∈U₀) : surplus weights α i j u*(d:ℝ)^2 ≤ (success u).card := by
    by_cases active : 100*α<weights u i*weights u j
    · have h := many_pairs (left u) (right u) (badLeft u) (badRight u) (leftFew u hu active) (rightFew u hu active)
      rw [leftSize u hu,rightSize u hu] at h
      simp only [success,active,ite_true,surplus,max_eq_right (sub_nonneg.mpr active.le)]
      nlinarith only [h,mul_nonneg ha (sq_nonneg (d:ℝ))]
    · simp [success,active,surplus,max_eq_left (sub_nonpos.mpr (le_of_not_gt active))]
  have total := sum_le_sum (s := U₀) estimate
  rw [←sum_mul] at total
  have before := mul_lt_mul_of_pos_right edge.2 (sq_pos_of_pos dp)
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin]
  exact_mod_cast (by nlinarith [show (0:ℝ)<d^2 by positivity] :
    3*(5:ℝ)^2*(d*d) < ∑ u∈U₀, ((success u).card:ℝ))

end Overfull.BoundarySwitchChoice
