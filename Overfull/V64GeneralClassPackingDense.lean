import Overfull.V64GeneralClassPackingProjection
import Overfull.V64GeneralClassPacking

/-! The matching decomposition of the regular case of Corollary 11.5.
The data arise from the fixed local bijections of Lemma 8.2 and preserve
the six residual Petersen matching types on all original edge copies. -/

namespace Overfull.V64

open Finset
open scoped Classical

structure PetersenPacking {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E) (D : ℕ) where
  project : V → PetersenVertex
  tight : ∀ w, G.Tight D (Multigraph.vertexFiber project w)
  transfer : G.MatchingLift project
  quotient : MatchingPackingData (G.contract project) D
  layout : PetersenWeights.Layout (G.contract project)
  slots : quotient.slot = layout.slot
  simple : ∀ s, ∃! e, quotient.slot e = s ∧ quotient.label e = none

theorem regular_petersen_packing_of_edmonds (edmonds : EdmondsMatchingPolytopeTheorem) (ten : PlantholtTipnisTen)
    {c : ℝ} (cp : 0 < c) (c1 : c < 1) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ {D r : ℕ} (_hr : 0 < r) {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E},
      n₀ ≤ Fintype.card V → 0 < D → G.Feasible D → G.MultiplicityLE r → G.Regular D →
      (r:ℝ)*Fintype.card V ≤ (6-c)*D → ¬ G.OneFactorization D → Nonempty (PetersenPacking G D) := by
  classical
  obtain ⟨N,pos,regular⟩ := regular_structure_of_edmonds edmonds ten c cp c1
  obtain ⟨q₀,_,glue⟩ := contraction_of_tight_sets (fiveTight_of_edmonds edmonds)
  refine ⟨max N (6*q₀),pos.trans_le (le_max_left _ _),?_⟩
  intro D r hr V E _ _ G big hd feasible cap reg dense bad
  have large := (le_max_left N (6*q₀)).trans big
  have qWide := (le_max_right N (6*q₀)).trans big
  have noColor : ¬ G.Colorable D := fun h => bad ((G.colorable_iff_oneFactorization_of_regular reg).mp h)
  obtain ⟨X,family,missing,_,b,R,obs,quotient⟩ := regular D r hr V E G large hd feasible cap noColor reg dense
  let q := evenOrder D r hr
  have capacity : D ≤ r*(q-1) := evenOrder_capacity D hr
  have rn : r*Fintype.card V ≤ 6*D := by
    have read : (r:ℝ)*Fintype.card V ≤ 6*D := by nlinarith only [dense,mul_nonneg cp.le (Nat.cast_nonneg D)]
    exact_mod_cast read
  have nle : Fintype.card V ≤ 6*(q-1) := by
    apply Nat.le_of_mul_le_mul_left (c := r) _ hr
    calc r*Fintype.card V ≤ 6*D := rn
         _ ≤ 6*(r*(q-1)) := Nat.mul_le_mul_left 6 capacity
         _ = _ := Nat.mul_left_comm ..
  have upper (i : Fin 5) : (X i).card ≤ 4*q-1 := by
    have low := Multigraph.size_of_tight_family hr cap family
    have rest := card_nsmul_le_sum (univ.erase i) (fun j => (X j).card) (q-1) (fun j _ => low j)
    have four : (univ.erase i).card = 4 := by rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    rw [four,smul_eq_mul] at rest
    have fit : ∑ j, (X j).card ≤ Fintype.card V := by
      rw [← card_biUnion (s := univ) (t := X) (fun i _ j _ ne => family.2 i j ne)]
      exact card_le_univ _
    have split := add_sum_erase univ (fun j => (X j).card) (mem_univ i)
    omega
  obtain ⟨π,l,blocks,single,pairs⟩ := quotient.whole_projection
  have tight (w : PetersenVertex) : G.Tight D (Multigraph.vertexFiber π w) := by
    by_cases hw : w ∈ Set.range l
    · obtain ⟨i,rfl⟩ := hw
      rw [blocks]
      exact (family.1 i).2
    · obtain ⟨v,hv⟩ := single w hw
      rw [hv]
      exact G.tight_singleton D v
  have small (w : PetersenVertex) : (Multigraph.vertexFiber π w).card ≤ 4*q-1 := by
    by_cases hw : w ∈ Set.range l
    · obtain ⟨i,rfl⟩ := hw
      rw [blocks]
      exact upper i
    · obtain ⟨v,hv⟩ := single w hw
      rw [hv,card_singleton]
      have h : 2 ≤ q := evenOrder_two_le D hr
      omega
  obtain ⟨first,second⟩ := glue D r hr hd V PetersenVertex E G π feasible cap tight
  have regQ : (G.contract π).Regular D := by
    convert G.regular_contract π feasible reg tight using 1
  have feasQ : (G.contract π).Feasible D := by convert first.1 using 1
  have petersen : PetersenObstruction (G.contract π) D := by
    refine ⟨feasQ,regQ,fun a b => (pairs a b) ▸ obs.2.2.1 a b,?_⟩
    obtain ⟨cycle,along,odd⟩ := obs.2.2.2
    exact ⟨cycle,along,by simpa only [pairs] using odd⟩
  obtain ⟨lift⟩ := (second (by change q₀ ≤ q; omega) small).2.2 reg
  obtain ⟨p,layout,simple⟩ := petersen.matchingPacking_with_slots
  exact ⟨⟨π,tight,lift,p,⟨p.slot,layout⟩,rfl,simple⟩⟩

theorem regular_packing_of_edmonds (edmonds : EdmondsMatchingPolytopeTheorem) (ten : PlantholtTipnisTen)
    {c : ℝ} (cp : 0 < c) (c1 : c < 1) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ {D r : ℕ} (_hr : 0 < r) {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E},
      n₀ ≤ Fintype.card V → 0 < D → G.Feasible D → G.MultiplicityLE r → G.Regular D →
      (r:ℝ)*Fintype.card V ≤ (6-c)*D → ¬ G.OneFactorization D → Nonempty (MatchingPackingData G D) := by
  obtain ⟨N,pos,give⟩ := regular_petersen_packing_of_edmonds edmonds ten cp c1
  refine ⟨N,pos,?_⟩
  intro D r hr V E _ _ G big hd feasible cap reg dense bad
  obtain ⟨p⟩ := give hr big hd feasible cap reg dense bad
  exact p.transfer.liftPacking p.quotient

end Overfull.V64
