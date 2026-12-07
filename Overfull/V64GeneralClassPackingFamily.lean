import Overfull.V64GeneralClassPackingCounts

/-! Corollary 11.5(2). Retain one residual Petersen row for the packing,
or retain any five residual rows for a perfect matching cover. -/

namespace Overfull.V64

open Finset PetersenWeights
open scoped Classical

namespace Multigraph

variable {V E : Type*} (G : Overfull.V64.Multigraph V E)

def DisjointPerfectPacking (k : ℕ) : Prop :=
  ∃ M : Fin k → Finset E, (∀ i, G.IsPerfectMatching (M i)) ∧ ∀ i j, i ≠ j → Disjoint (M i) (M j)

def PerfectCoverAtMost (k : ℕ) : Prop :=
  ∃ h ≤ k, ∃ M : Fin h → Finset E, (∀ i, G.IsPerfectMatching (M i)) ∧ ∀ e, ∃ i, e ∈ M i

end Multigraph

namespace MatchingPackingData

variable {V E : Type*} [Fintype E] {G : Multigraph V E} {D : ℕ} (p : MatchingPackingData G D)

abbrev ExtraIndex := (j : Row) × Fin (p.count j)

omit [Fintype E] in
theorem card_extraIndex : Fintype.card p.ExtraIndex = D-3 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have := p.degree_eq
  omega

noncomputable def indexedExtra (i : p.ExtraIndex) : Finset E := p.extraSet i.1 i.2.val

theorem indexedExtra_disjoint {i j : p.ExtraIndex} (ne : i ≠ j) : Disjoint (p.indexedExtra i) (p.indexedExtra j) := by
  apply disjoint_left.mpr
  intro e hi hj
  have eq := Option.some.inj ((p.mem_extraSet.mp hi).symm.trans (p.mem_extraSet.mp hj))
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  obtain ⟨rfl,same⟩ := Prod.mk.inj eq
  exact ne (congrArg (Sigma.mk i) (Fin.ext same))

theorem indexedExtra_row_disjoint (i : p.ExtraIndex) (j : Row) : Disjoint (p.indexedExtra i) (p.rowSet j) := by
  apply disjoint_left.mpr
  intro e hi hj
  exact Option.some_ne_none _ ((p.mem_extraSet.mp hi).symm.trans (p.mem_rowSet.mp hj).1)

include p in
theorem packed : G.DisjointPerfectPacking (D-2) := by
  classical
  let I := Option p.ExtraIndex
  have count : Fintype.card I = D-2 := by
    rw [Fintype.card_option,p.card_extraIndex]
    have := p.degree_eq
    omega
  let ν := (Fintype.equivFinOfCardEq count).symm
  let M (i : I) := i.elim (p.rowSet 0) p.indexedExtra
  have perfect (i : I) : G.IsPerfectMatching (M i) := by
    cases i with
    | none => exact p.row_perfect 0
    | some i => exact p.extra_perfect i.2.isLt
  have apart (i j : I) (ne : i ≠ j) : Disjoint (M i) (M j) := by
    cases i with
    | none =>
      cases j with
      | none => exact (ne rfl).elim
      | some j => exact (p.indexedExtra_row_disjoint j 0).symm
    | some i =>
      cases j with
      | none => exact p.indexedExtra_row_disjoint i 0
      | some j => exact p.indexedExtra_disjoint fun eq => ne (congrArg some eq)
  exact ⟨fun i => M (ν i),fun i => perfect _,fun i j ne => apart _ _ (fun h => ne (ν.injective h))⟩

include p in
theorem covered : G.PerfectCoverAtMost (D+2) := by
  classical
  let J := {i : Row // i ≠ 0}
  let I := p.ExtraIndex ⊕ J
  have five : Fintype.card J = 5 := by decide
  have size : Fintype.card I = D+2 := by
    rw [Fintype.card_sum,p.card_extraIndex,five]
    have := p.degree_eq
    omega
  let ν := (Fintype.equivFinOfCardEq size).symm
  let M : I → Finset E := Sum.elim p.indexedExtra (fun i : J => p.rowSet i.val)
  have perfect (i : I) : G.IsPerfectMatching (M i) := by
    rcases i with i | i
    · exact p.extra_perfect i.2.isLt
    · exact p.row_perfect i.val
  refine ⟨D+2,le_rfl,fun i => M (ν i),fun i => perfect _,?_⟩
  intro e
  have hit : ∃ i : I, e ∈ M i := by
    cases h : p.label e with
    | none =>
      let s := p.slot e
      have choose : ∃ j : J, s ∈ rowSlots j.val := by
        by_cases zero : (rows s).1 = 0
        · exact ⟨⟨(rows s).2,fun eq => (rows_of_edges.1 s) (zero.trans eq.symm)⟩,row_mem.mpr (Or.inr rfl)⟩
        · exact ⟨⟨(rows s).1,zero⟩,row_mem.mpr (Or.inl rfl)⟩
      obtain ⟨j,hj⟩ := choose
      exact ⟨.inr j,p.mem_rowSet.mpr ⟨h,hj⟩⟩
    | some x =>
      obtain ⟨j,k⟩ := x
      exact ⟨.inl ⟨j,⟨k,p.range e j k h⟩⟩,p.mem_extraSet.mpr h⟩
  obtain ⟨i,hi⟩ := hit
  exact ⟨ν.symm i,by change e ∈ M (ν (ν.symm i)); rwa [ν.apply_symm_apply]⟩

end MatchingPackingData
end Overfull.V64
