import Overfull.V64GeneralClassPackingRestriction
import Overfull.V64GeneralClassThreshold

/-! Proposition 11.6(2), the partition into Δ−3 matchings and a
three-feasible remainder of chromatic index four with a six-matching
double cover. All matching classes concern the edges of the given graph. -/

namespace Overfull.V64

open Finset
open scoped Classical

theorem general_cubic_remainder_of_edmonds (edmonds : EdmondsMatchingPolytopeTheorem) (ten : PlantholtTipnisTen)
    {c : ℝ} (cp : 0 < c) (c1 : c < 1) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ {D r : ℕ} (_hr : 0 < r) {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E},
      n₀ ≤ G.order → 0 < D → G.Feasible D → G.MultiplicityLE r → (r:ℝ)*G.order ≤ (5-c)*D → ¬ G.Colorable D →
      ∃ (R : Finset E) (M : Fin (D-3) → Finset E), G.PartitionsComplement R M ∧
        (G.onEdges R).Feasible 3 ∧ (G.onEdges R).chromaticIndex = 4 ∧ (G.onEdges R).MatchingCover 2 6 := by
  classical
  obtain ⟨N,pos,packing⟩ := regular_packing_of_edmonds edmonds ten (c := c/2) (by linarith) (by linarith)
  obtain ⟨L,old⟩ := four_old_of_edmonds edmonds ten c cp c1
  obtain ⟨B,_,scale⟩ := general_class_scale cp (max L 100)
  obtain ⟨_,complete⟩ := regular_completion
  refine ⟨max N B,pos.trans_le (le_max_left _ _),?_⟩
  intro D r hr V E _ _ G big hd feasible cap dense bad
  let n := Fintype.card V
  let q := evenOrder D r hr
  let t := completionOrder D r hr n
  have limits := scale hr ((le_max_right _ _).trans big) dense
  have room := (Nat.mul_le_mul_right r (le_max_left L 100)).trans limits.1
  have minimum : 100 ≤ q := (le_max_right L 100).trans limits.2.1
  have oldBounds := (old D r hr hd room V E G feasible cap bad dense).2.2
  have tLow : q-1 ≤ t := by unfold t completionOrder; split_ifs <;> omega
  have tHigh : t ≤ q := by unfold t completionOrder; split_ifs <;> omega
  have nSmall : n ≤ 5*(q-1) := limits.2.2.2
  have fit : n*D ≤ (4*q+t)*D := Nat.mul_le_mul_right D (by omega)
  rw [Nat.add_mul] at fit
  have df : G.deficiency D ≤ t*D := by
    change G.deficiency D+4*q*D ≤ n*D at oldBounds
    omega
  obtain ⟨W,F,instW,instF,H,Y,induced,added,reg,feasH,capH,_,_⟩ := complete D r hr hd minimum V E G feasible cap df
  obtain ⟨i,j,eq⟩ := induced
  have card : Y.card = n := (Fintype.card_coe Y).symm.trans (Fintype.card_congr i).symm
  have order : Fintype.card W = n+t := by rw [← card_add_card_compl Y,card,added]
  have no : ¬ H.OneFactorization D := by
    rintro ⟨χ,proper,_⟩
    have read := H.colorable_inducedOn (show H.Colorable D from ⟨χ,proper⟩) Y
    rw [← eq] at read
    exact bad ((G.reindex_colorable i j).mp read)
  have short : r*t ≤ D+3*r := by
    have a := Nat.mul_le_mul_left r tHigh
    have b : q*r < D+3*r := evenOrder_predecessor D hr
    nlinarith only [a,b]
  have slack : 6*(r:ℝ) ≤ c*D := by
    have p0 := limits.2.2.1
    have csmall : c^2 ≤ c := by nlinarith only [mul_nonneg cp.le (sub_nonneg.mpr c1.le)]
    have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg _
    linarith [mul_le_mul_of_nonneg_right csmall (Nat.cast_nonneg D)]
  have denseH : (r:ℝ)*Fintype.card W ≤ (6-c/2)*D := by
    have bound : (r:ℝ)*t ≤ D+3*r := by exact_mod_cast short
    change (r:ℝ)*n ≤ (5-c)*D at dense
    rw [order,Nat.cast_add,mul_add]
    linarith
  have largeH : N ≤ Fintype.card W := by
    rw [order]
    exact ((le_max_left _ _).trans big).trans (Nat.le_add_right n t)
  obtain ⟨p⟩ := packing hr largeH hd feasH capH reg denseH no
  exact Multigraph.InducedAt.restrict_packing ⟨i,j,eq⟩ p bad

end Overfull.V64
