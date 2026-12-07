import Overfull.V64GeneralClassPackingCycles
import Overfull.V64GeneralClassResistanceTheorem

/-! All three conclusions of Corollary 11.5, with the six indexed
perfect matchings fixed before the choice of a row to delete. -/

namespace Overfull.V64

open Finset PetersenWeights
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {G : Multigraph V E} {D : ℕ}

namespace MatchingPackingData

variable (p : MatchingPackingData G D)

omit [Fintype V] in
theorem indexed_extra_covers {e : E} (outside : e ∉ p.residual) : ∃ i : p.ExtraIndex, e ∈ p.indexedExtra i := by
  cases h : p.label e with
  | none => exact (outside (p.mem_residual.mpr h)).elim
  | some x =>
    obtain ⟨j,k⟩ := x
    exact ⟨⟨j,⟨k,p.range _ _ _ h⟩⟩,p.mem_extraSet.mpr h⟩

omit [Fintype V] in
theorem residual_extra_partition :
    ∃ M : Fin (D-3) → Finset E, (∀ i, G.IsPerfectMatching (M i)) ∧ G.PartitionsComplement p.residual M := by
  let ν := (Fintype.equivFinOfCardEq p.card_extraIndex).symm
  let M (i : Fin (D-3)) := p.indexedExtra (ν i)
  have perfect (i) : G.IsPerfectMatching (M i) := p.extra_perfect (ν i).2.isLt
  refine ⟨M,perfect,fun i => (perfect i).1,fun i j ne => p.indexedExtra_disjoint (fun h => ne (ν.injective h)),?_,?_⟩
  · intro i
    exact disjoint_left.mpr fun e he hi => Option.some_ne_none _ ((p.mem_extraSet.mp hi).symm.trans (p.mem_residual.mp he))
  · intro e
    by_cases h : e ∈ p.residual
    · exact Or.inl h
    · obtain ⟨i,hi⟩ := p.indexed_extra_covers h
      exact Or.inr ⟨ν.symm i,by simpa only [M,ν.apply_symm_apply] using hi⟩

omit [Fintype V] in
theorem row_frequency {e : E} (he : e ∈ p.residual) : (univ.filter (fun j => e ∈ p.rowSet j)).card = 2 := by
  classical
  let s := p.slot e
  have eq : univ.filter (fun j => e ∈ p.rowSet j) = {(rows s).1,(rows s).2} := by
    ext j
    simp [p.mem_rowSet,p.mem_residual.mp he,row_mem,s]
  rw [eq,card_pair (rows_of_edges.1 s)]

end MatchingPackingData

theorem PetersenPacking.two_factor_partition (p : PetersenPacking G D) (j : Row) :
    ∃ M : Fin (D-2) → Finset E, (∀ i, G.IsPerfectMatching (M i)) ∧ G.PartitionsComplement (p.cycleEdges j) M := by
  let P := p.lifted
  obtain ⟨N,perfect,part⟩ := P.residual_extra_partition
  let M (i : Option (Fin (D-3))) := i.elim (P.rowSet j) N
  let ν : Fin (D-2) ≃ Option (Fin (D-3)) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin,Fintype.card_option]
    have := P.degree_eq
    omega)
  have sub : P.rowSet j ⊆ P.residual := fun e he => P.mem_residual.mpr (P.mem_rowSet.mp he).1
  have perf (i) : G.IsPerfectMatching (M i) := by cases i with
    | none => exact P.row_perfect j
    | some i => exact perfect i
  have dis (i k) (ne : i ≠ k) : Disjoint (M i) (M k) := by
    cases i with
    | none =>
      cases k with
      | none => exact (ne rfl).elim
      | some k => exact (part.2.2.1 k).mono_left sub
    | some i =>
      cases k with
      | none => exact ((part.2.2.1 i).mono_left sub).symm
      | some k => exact part.2.1 i k (fun h => ne (congrArg some h))
  have apart (i) : Disjoint (p.cycleEdges j) (M i) := by
    cases i with
    | none => exact disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
    | some i => exact (part.2.2.1 i).mono_left sdiff_subset
  refine ⟨fun i => M (ν i),fun i => perf _,fun i => (perf _).1,fun i k ne => dis _ _ (fun h => ne (ν.injective h)),fun i => apart _,?_⟩
  intro e
  rcases part.2.2.2 e with h | ⟨i,hi⟩
  · by_cases use : e ∈ P.rowSet j
    · exact Or.inr ⟨ν.symm none,by simpa only [ν.apply_symm_apply,M,Option.elim_none] using use⟩
    · exact Or.inl (mem_sdiff.mpr ⟨h,use⟩)
  · exact Or.inr ⟨ν.symm (some i),by simpa only [ν.apply_symm_apply,M,Option.elim_some] using hi⟩

theorem matching_packing_complete_of_edmonds (edmonds : EdmondsMatchingPolytopeTheorem) (ten : PlantholtTipnisTen)
    {c : ℝ} (cp : 0 < c) (c1 : c < 1) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ {D r : ℕ} (_hr : 0 < r) {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E},
      n₀ ≤ G.order → 0 < D → G.Feasible D → G.MultiplicityLE r → G.Regular D →
      (r:ℝ)*G.order ≤ (6-c)*D →
      (¬ G.OneFactorization D → ∃ p : PetersenPacking G D,
        (∃ M : Fin (D-3) → Finset E, (∀ i, G.IsPerfectMatching (M i)) ∧ G.PartitionsComplement p.lifted.residual M) ∧
        (G.onEdges p.lifted.residual).Regular 3 ∧ (G.onEdges p.lifted.residual).Feasible 3 ∧
        (∀ j, G.IsPerfectMatching (p.lifted.rowSet j)) ∧
        (∀ e ∈ p.lifted.residual, (univ.filter (fun j => e ∈ p.lifted.rowSet j)).card = 2) ∧
        (∀ j, let H := G.onEdges (p.cycleEdges j)
          H.Regular 2 ∧ (∃ C Q : H.bundleSupport.ConnectedComponent, C ≠ Q ∧
            ∀ K : H.bundleSupport.ConnectedComponent, Odd K.supp.toFinset.card ↔ K = C ∨ K = Q) ∧
          ∃ M : Fin (D-2) → Finset E, (∀ i, G.IsPerfectMatching (M i)) ∧ G.PartitionsComplement (p.cycleEdges j) M) ∧
        G.HasResistance D 2) ∧
      G.DisjointPerfectPacking (D-2) ∧ G.PerfectCoverAtMost (D+2) ∧
      (¬ G.OneFactorization D → ∀ k, G.DisjointPerfectPacking k → k ≤ D-2) ∧
      ∀ {s : ℕ} (d : Fin s → ℕ), (∀ i, 0 < d i) → ∑ i, d i = D → (∃ i, 2 ≤ d i) → G.DegreePartition d := by
  obtain ⟨N,pos,base⟩ := matching_packing_of_edmonds edmonds ten cp c1
  obtain ⟨B,_,packing⟩ := regular_petersen_packing_of_edmonds edmonds ten cp c1
  refine ⟨max N B,pos.trans_le (le_max_left _ _),?_⟩
  intro D r hr V E _ _ G big hd feasible cap reg dense
  have result := base hr ((le_max_left _ _).trans big) hd feasible cap reg dense
  refine ⟨?_,result.2⟩
  intro no
  obtain ⟨p⟩ := packing hr ((le_max_right _ _).trans big) hd feasible cap reg dense no
  have resistance : G.HasResistance D 2 := ⟨p.colorable_erase_two,Multigraph.regular_resistance_ge_two reg
    (G.even_order_of_regular_noOverfull hd reg feasible.2) (fun col => no ((G.colorable_iff_oneFactorization_of_regular reg).mp col))⟩
  refine ⟨p,p.lifted.residual_extra_partition,p.lifted.residual_regular,p.lifted.residual_feasible,
    p.lifted.row_perfect,fun _ => p.lifted.row_frequency,?_,resistance⟩
  intro j
  have cycles := p.two_odd_cycles j
  exact ⟨cycles.1,cycles.2,p.two_factor_partition j⟩

end Overfull.V64
