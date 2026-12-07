import Overfull.V64GeneralClassFive
import Overfull.V64GeneralClassMinimal
import Overfull.V64GeneralClassNine
import Overfull.V64GeneralClassThreshold

/-! Theorem 1.4(2). Every minimal noncolorable labeled subgraph is the
full induced expansion of a nine-vertex Petersen deletion, for every
prescribed family of four nontrivial disjoint tight odd sets. -/

namespace Overfull.V64

open Finset
open scoped Classical

theorem general_structure_of_edmonds (edmonds : EdmondsMatchingPolytopeTheorem)
    (eight : PlantholtEight) (nine : PlantholtTipnisNine) (ten : PlantholtTipnisTen) :
    ∀ c : ℝ, 0 < c → c < 1 → ∃ n₀ : ℕ, 0 < n₀ ∧
      ∀ {D r : ℕ} (_hr : 0 < r) {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E},
      n₀ ≤ Fintype.card V → 0 < D → G.Feasible D → G.MultiplicityLE r → ¬ G.Colorable D →
      (r:ℝ)*Fintype.card V ≤ (5-c)*D → G.GeneralStructure D := by
  classical
  intro c cp c1
  obtain ⟨l₁,claim⟩ := four_old_of_edmonds edmonds ten c cp c1
  obtain ⟨l₂,induced⟩ := minimal_tight_of_edmonds edmonds ten cp c1
  obtain ⟨q₀,compress⟩ := prescribed_contraction (fiveTight_of_edmonds edmonds)
  let L := max (max l₁ l₂) q₀
  obtain ⟨n₀,pos,scale⟩ := general_class_scale cp L
  refine ⟨n₀,pos,?_⟩
  intro D r hr V E _ _ G big hd feasible cap noColor dense
  obtain ⟨ratio,qLarge,quad,nUpper⟩ := scale hr big dense
  have ratio₁ := (Nat.mul_le_mul_right r ((le_max_left l₁ l₂).trans (le_max_left _ q₀))).trans ratio
  have ratio₂ := (Nat.mul_le_mul_right r ((le_max_right l₁ l₂).trans (le_max_left _ q₀))).trans ratio
  have qsize := (le_max_right (max l₁ l₂) q₀).trans qLarge
  obtain ⟨X₀,U₀,family₀,_⟩ := (claim D r hr hd ratio₁ V E G feasible cap noColor dense).1
  refine ⟨⟨X₀,family₀⟩,?_⟩
  intro X family
  apply Multigraph.generalClass_converse family
  intro S minimal
  obtain ⟨all,tight,order⟩ := induced hr hd ratio₂ feasible cap dense S minimal
  let B := univ.biUnion X
  have difference := prescribed_difference_at_most_five hr hd cp quad dense feasible cap tight order family
  have upper := general_block_upper hr cap family nUpper
  let T := B ∪ S.1
  have subT : B ⊆ T := subset_union_left
  obtain ⟨π,_,_,Qfeasible,Qbad⟩ := compress hr hd qsize T X feasible cap family subT upper
    (minimal.prop.inducedOn (show S.1 ⊆ T from subset_union_right))
  have five : 5 ≤ (S.1 \ B).card := by
    by_contra! less
    apply Qbad
    apply eight D _ _ _ _ Qfeasible
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
    have eq : T \ univ.biUnion X = S.1 \ B := by ext v; simp [T,B]; tauto
    rw [eq]
    omega
  change (S.1 \ B).card + (B \ S.1).card ≤ 5 at difference
  have includeB : B ⊆ S.1 := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  have count : (S.1 \ B).card = 5 := by omega
  obtain ⟨π,blocks,single,feas,bad⟩ := compress hr hd qsize S.1 X feasible cap family includeB upper
    (minimal.prop.inducedOn (Subset.rfl))
  let W := Fin 4 ⊕ ↥(S.1 \ B : Finset V)
  let H := G.inducedOn S.1
  let Q := H.contract π
  have size : Fintype.card W = 9 := by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,count]
  obtain ⟨b,R,z,ι,petersen,pairs⟩ := nine D W _ Q size feas bad
  refine ⟨all,tight,includeB,count,b,R,z,petersen,?_⟩
  let labels : Fin 4 ↪ W := ⟨Sum.inl,Sum.inl_injective⟩
  refine Multigraph.PetersenQuotient.of_named_contraction π labels blocks ?_ z ι ?_
  · intro w hw
    rcases w with i | v
    · exact (hw ⟨i,rfl⟩).elim
    · exact ⟨_,single v⟩
  · intro a b
    convert pairs a b using 1
    congr 2
    exact Subsingleton.elim _ _

end Overfull.V64
