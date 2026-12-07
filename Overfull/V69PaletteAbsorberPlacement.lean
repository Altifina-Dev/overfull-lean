import Overfull.V69PaletteAbsorberLoads

/-! Simultaneous placement of auxiliary trails with frequency-dependent
charges at each free internal vertex. -/

namespace Overfull.V69.Palette.Absorber
open SimpleGraph Finset HostTrails
open scoped Classical

variable {V E J : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem weighted_trails [Fintype J] {A B C : Finset V} {g h d b q n : ℕ}
    (den : Density G A B C g h) (arcs : Finset E) (r : E → Kind V) (piece : J → Finset E)
    (F : Finset (Sym2 V)) (valid : ∀ i ∈ arcs, (r i).valid A B C)
    (size : ∀ j, (piece j).card ≤ 3) (freq : ∀ i, (univ.filter (fun j => i ∈ piece j)).card ≤ n)
    (w : E → ℕ) (pos : ∀ i ∈ arcs, 0<w i) (cap : ∀ i ∈ arcs, w i≤n)
    (initial : ∀ v, (forbiddenNeighbors F v).card ≤ d)
    (prescribed : ∀ v, (arcs.filter (fun i => v ∈ ends (r i))).card ≤ b) (hq : 0 < q)
    (space : 4*(∑ i ∈ arcs,w i)/q+18*n+6+2*(d+6*(b+(q+n))) < g) :
    ∃ xs, Layout G A B C r piece F (q+n) arcs xs ∧ (∀ v, loadAt w xs arcs v ≤ q+n) ∧
      ∀ v, (forbiddenNeighbors (F ∪ usedEdges r xs arcs) v).card ≤ d+6*(b+(q+n)) := by
  classical
  have build (s : Finset E) (sub : s ⊆ arcs) :
      ∃ xs, Layout G A B C r piece F (q+n) s xs ∧ ∀ v, loadAt w xs s v ≤ q+n := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => [],?_,by simp [loadAt]⟩
      constructor <;> simp
    | @insert i s fresh ih =>
      have si : s ⊆ arcs := (subset_insert _ _).trans sub
      have it := sub (mem_insert_self i s)
      obtain ⟨xs,old,oldLoad⟩ := ih si
      let busy := univ.filter (fun v : V => q ≤ loadAt w xs s v)
      let site (j : E) := if j ∈ s then vertices (r j) (xs j) else ends (r j)
      let guard := busy ∪ (coarcs piece i).biUnion site
      have shortRows j (hj : j ∈ s) := (old.placed j hj).length_le G
      have bc : busy.card ≤ 4*(∑ j ∈ arcs,w j)/q :=
        (weighted_busy w xs s q hq shortRows).trans (Nat.div_le_div_right (Nat.mul_le_mul_left 4
          (sum_le_sum_of_subset si)))
      have sc (j : E) : (site j).card ≤ 6 := by
        by_cases hj : j ∈ s
        · simpa [site,hj] using trail_vertices_card (r j) (xs j) (shortRows j hj)
        · rw [show site j = ends (r j) by simp [site,hj]]
          unfold ends
          exact card_le_two.trans (by decide)
      have gc : guard.card ≤ 4*(∑ j ∈ arcs,w j)/q+18*n := by
        apply (card_union_le _ _).trans (Nat.add_le_add bc _)
        exact (card_biUnion_le_card_mul _ _ 6 (fun j _ => sc j)).trans (by
          have hc := coarcs_limit piece n size freq i
          omega)
      have pre (v : V) := (card_le_card (filter_subset_filter (fun j => v ∈ ends (r j)) si)).trans (prescribed v)
      have deg := occupied_degree r xs s F initial pre old.load shortRows
      obtain ⟨ys, placed, clear, safe⟩ := place_one G den (r i) (valid i it) guard
        (F ∪ usedEdges r xs s) deg (by omega)
      let next (j : E) := if j=i then ys else xs j
      have newAt : next i = ys := by simp [next]
      have oldAt (j : E) (hj : j ∈ s) : next j = xs j := by
        have ne : j ≠ i := fun h => fresh (h ▸ hj)
        simp [next,ne]
      have avoid (j : E) (hj : j ∈ coarcs piece i) : Disjoint ys.toFinset (site j) :=
        disjoint_left.mpr (fun x hx hit =>
          clear x (List.mem_toFinset.mp hx) (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,hit⟩)))
      have endSub (j : E) : ends (r j) ⊆ site j := by
        by_cases hj : j ∈ s
        · simp [site,hj,vertices]
        · simp [site,hj]
      have midSub (j : E) (hj : j ∈ s) : (xs j).toFinset ⊆ site j := by
        simp [site,hj,vertices]
      have edgeFree (j : E) (hj : j ∈ s) : Disjoint (edges (r i).src ys (r i).dst).toFinset
          (edges (r j).src (xs j) (r j).dst).toFinset := disjoint_left.mpr (fun e he hit =>
        safe e (List.mem_toFinset.mp he) (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,hit⟩)))
      have increment (v : V) : loadAt w next (insert i s) v ≤ q+n := by
        have rest : s.filter (fun j => v ∈ next j) = s.filter (fun j => v ∈ xs j) := by
          apply filter_congr; intro j hj; rw [oldAt j hj]
        simp only [loadAt,filter_insert,rest,newAt]
        split_ifs with hit
        · have low : ¬q ≤ loadAt w xs s v := fun high =>
            clear v hit (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,high⟩))
          rw [sum_insert (notMem_mono (filter_subset _ _) fresh)]
          change w i+loadAt w xs s v ≤ _
          have := cap i it
          omega
        · exact oldLoad v
      refine ⟨next, ?_,increment⟩
      constructor
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · simpa only [newAt] using placed
        · simpa only [oldAt j hj] using old.placed j hj
      · intro j hj e he
        rcases mem_insert.mp hj with rfl | hj
        · exact fun hit => safe e (newAt ▸ he) (mem_union_left _ hit)
        · exact old.initial j hj e (oldAt j hj ▸ he)
      · intro j hj k hk ne
        rcases mem_insert.mp hj with rfl | hj
        · have hk := (mem_insert.mp hk).resolve_left ne.symm
          simpa only [newAt,oldAt k hk] using edgeFree k hk
        · rcases mem_insert.mp hk with rfl | hk
          · have jOld : j ∈ s := (mem_insert.mp hj).resolve_left ne
            simpa only [newAt,oldAt j jOld] using (edgeFree j jOld).symm
          · simpa only [oldAt j hj,oldAt k hk] using old.apart j hj k hk ne
      · intro j hj k hk
        rcases mem_insert.mp hj with rfl | hj
        · simpa only [newAt] using (avoid k hk).mono_right (endSub k)
        · simpa only [oldAt j hj] using old.endpoints j hj k hk
      · intro j hj k hk together ne
        rcases mem_insert.mp hj with rfl | hj
        · have hk := (mem_insert.mp hk).resolve_left ne.symm
          simpa only [newAt,oldAt k hk] using (avoid k together).mono_right (midSub k hk)
        · rcases mem_insert.mp hk with rfl | hk
          · have jOld : j ∈ s := (mem_insert.mp hj).resolve_left ne
            simpa only [newAt,oldAt j jOld] using ((avoid j (coarc_symm piece together)).mono_right (midSub j jOld)).symm
          · simpa only [oldAt j hj,oldAt k hk] using old.interiors j hj k hk together ne

      · intro v
        exact (plain_load w next _ _ (fun j hj => pos j (sub hj))).trans (increment v)
  obtain ⟨xs,out,load⟩ := build arcs (Subset.rfl)
  exact ⟨xs,out,load,occupied_degree r xs arcs F initial prescribed out.load (fun j hj => (out.placed j hj).length_le G)⟩

end Overfull.V69.Palette.Absorber
