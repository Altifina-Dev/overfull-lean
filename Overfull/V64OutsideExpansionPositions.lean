import Overfull.V64OutsideAttachments
import Overfull.V64PetersenMatchingRows
import Overfull.V64SharpPetersen

/-! The Petersen condition in Lemma 11.4 is exactly the existence of
a perfect matching with one endpoint on each side of the five-five cut. -/

namespace Overfull.V64.OutsideAttachments

open Finset PetersenWeights
open scoped Classical

def CrossingPerfectMatching (S : Finset PetersenVertex) : Prop :=
  ∃ M : Finset Slot, IsPerfect M ∧ ∀ p ∈ M, ((ends p).1 ∈ S ↔ (ends p).2 ∉ S)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem unblocked_crosses : ∀ (S : Finset PetersenVertex), S.card = 5 →
    ∀ j : Row, ¬ blocked S j → ∀ p ∈ rowSlots j, ((ends p).1 ∈ S ↔ (ends p).2 ∉ S) := by
  decide +kernel

theorem crossing_of_singleton_cap {S : Finset PetersenVertex} {D r : ℕ} (five : S.card = 5)
    (hr : 0 < r) (large : 6*r-3 < D) {E : Type*} [Fintype E] {R : Multigraph PetersenVertex E}
    (obs : PetersenObstruction R D) (cap : ∀ u ∈ S, ∀ v ∈ S, R.multiplicity u v ≤ r) :
    CrossingPerfectMatching S := by
  obtain ⟨c,total,weights⟩ := coefficients_of_nonfactorizable obs.2.2.1 obs.2.1 obs.1.2
    (fun h => obs.not_colorable ⟨h.choose,h.choose_spec.1⟩)
  obtain ⟨j,free⟩ := exists_unblocked_row hr large total weights (fun p inside => cap _ inside.1 _ inside.2)
  exact ⟨rowSlots j,row_perfect j,unblocked_crosses S five j free⟩

/-- Weight a crossing perfect matching so that all pairs of singleton
vertices have multiplicity at most one, in every degree at least three. -/
theorem crossing_petersen {S : Finset PetersenVertex} {D : ℕ} (hd : 3 ≤ D)
    (matching : CrossingPerfectMatching S) :
    ∃ c : Row → ℕ, SharpPetersen.degree c = D ∧ PetersenObstruction (SharpPetersen.graph c) D ∧
      ∀ u ∈ S, ∀ v ∈ S, (SharpPetersen.graph c).multiplicity u v ≤ 1 := by
  classical
  obtain ⟨M,perfect,cross⟩ := matching
  obtain ⟨j,rfl,_⟩ := (isPerfect_iff_row M).mp perfect
  let c (a : Row) := if a = j then D-3 else 0
  have degree : SharpPetersen.degree c = D := by simp [SharpPetersen.degree,c]; omega
  refine ⟨c,degree,degree ▸ SharpPetersen.obstruction c,?_⟩
  intro u hu v hv
  let R := SharpPetersen.graph c
  by_contra! high
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < R.multiplicity u v from Nat.zero_lt_of_lt high)
  have pair : ends e.1 = (u,v) ∨ ends e.1 = (v,u) := (mem_filter.mp he).2
  have internal : inside S e.1 := by
    rcases pair with h | h <;> simp [inside,h,hu,hv]
  have unused : e.1 ∉ rowSlots j := fun atRow => ((cross e.1 atRow).mp internal.1) internal.2
  have left : (rows e.1).1 ≠ j := fun eq => unused (row_mem.mpr (Or.inl eq.symm))
  have right : (rows e.1).2 ≠ j := fun eq => unused (row_mem.mpr (Or.inr eq.symm))
  have one : R.multiplicity (ends e.1).1 (ends e.1).2 = 1 := by
    rw [← (SharpPetersen.layout c).weight_eq_multiplicity,SharpPetersen.weight]
    simp [SharpPetersen.copies,c,left,right]
  rcases pair with h | h
  · rw [h] at one
    exact high.not_ge one.le
  · have swap : R.multiplicity u v = R.multiplicity v u := by
      unfold Multigraph.multiplicity
      congr 1
      ext f
      simp [Multigraph.parallelEdges,Multigraph.Joins,or_comm]
    rw [h] at one
    exact high.not_ge (swap.trans one).le

end Overfull.V64.OutsideAttachments
