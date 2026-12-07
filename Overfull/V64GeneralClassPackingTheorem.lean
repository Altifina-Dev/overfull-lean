import Overfull.V64GeneralClassPackingGroups

/-! The matching cover, maximum packing and the prescribed-degree
partition in Corollary 11.5(2) and (3), for the paper's full density range. -/

namespace Overfull.V64

open Finset
open scoped Classical

private theorem factor_packing {V E : Type*} [Fintype E] {G : Multigraph V E} {D : ℕ}
    (factor : G.OneFactorization D) : G.DisjointPerfectPacking (D-2) ∧ G.PerfectCoverAtMost (D+2) := by
  classical
  obtain ⟨col,proper,present⟩ := factor
  let M (i : Fin D) := univ.filter (fun e => col e = i)
  have perf (i) : G.IsPerfectMatching (M i) := by
    refine ⟨fun {v e f} he hf ae af => proper ae af ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm),?_⟩
    intro v
    obtain ⟨e,he,eq⟩ := present v i
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,eq⟩,he⟩
  let f : Fin (D-2) → Fin D := Fin.castLE (Nat.sub_le ..)
  refine ⟨⟨fun i => M (f i),fun i => perf _,?_⟩,D,by omega,M,perf,fun e => ⟨col e,by simp [M]⟩⟩
  intro i j ne
  exact disjoint_left.mpr fun e hi hj => ne (Fin.ext (congrArg (fun x : Fin D => x.val) ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)))

theorem matching_packing_of_edmonds (edmonds : EdmondsMatchingPolytopeTheorem) (ten : PlantholtTipnisTen)
    {c : ℝ} (cp : 0 < c) (c1 : c < 1) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ {D r : ℕ} (_hr : 0 < r) {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E},
      n₀ ≤ Fintype.card V → 0 < D → G.Feasible D → G.MultiplicityLE r → G.Regular D →
      (r:ℝ)*Fintype.card V ≤ (6-c)*D →
      (¬ G.OneFactorization D → ∃ p : MatchingPackingData G D,
        (G.onEdges p.residual).Regular 3 ∧ (G.onEdges p.residual).Feasible 3 ∧
        (G.onEdges p.residual).PerfectMatchingCover 2 6) ∧
      G.DisjointPerfectPacking (D-2) ∧ G.PerfectCoverAtMost (D+2) ∧
      (¬ G.OneFactorization D → ∀ k, G.DisjointPerfectPacking k → k ≤ D-2) ∧
      ∀ {s : ℕ} (d : Fin s → ℕ), (∀ i, 0 < d i) → ∑ i, d i = D → (∃ i, 2 ≤ d i) → G.DegreePartition d := by
  obtain ⟨N,pos,packing⟩ := regular_packing_of_edmonds edmonds ten cp c1
  refine ⟨N,pos,?_⟩
  intro D r hr V E _ _ G big hd feasible cap reg dense
  have data := packing hr big hd feasible cap reg dense
  have both : G.DisjointPerfectPacking (D-2) ∧ G.PerfectCoverAtMost (D+2) := by
    by_cases h : G.OneFactorization D
    · exact factor_packing h
    · obtain ⟨p⟩ := data h
      exact ⟨p.packed,p.covered⟩
  refine ⟨?_,both.1,both.2,fun bad _ => Multigraph.packing_max_of_nonfactorizable hd reg bad,?_⟩
  · intro no
    obtain ⟨p⟩ := data no
    exact ⟨p,p.residual_regular,p.residual_feasible,p.residual_cover⟩
  · intro s d _ total some
    obtain ⟨j,hj⟩ := some
    exact Multigraph.degreePartition_of_packing total hj reg both.1

end Overfull.V64
