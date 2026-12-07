import Overfull.V64CriticalFactors
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Switching two colors on the complement of an alternating component
and counting its endpoints in a multigraph. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E C : Type*} [Fintype V] [Fintype E] (G : Multigraph V E)

theorem support_edges_le_inducedEdgeCount (X : Finset V) :
    (G.bundleSupport.induce (X : Set V)).edgeFinset.card ≤ G.inducedEdgeCount X := by
  rw [← G.bundleSupport.card_filter_edgeFinset_toFinset_subset]
  apply card_le_card_of_surjOn G.unorderedEnds
  intro p hp
  obtain ⟨hp,within⟩ := mem_filter.mp hp
  obtain ⟨f,hf⟩ := (G.edge_mem_bundleSupport p).mp (SimpleGraph.mem_edgeFinset.mp hp)
  have pair := G.mem_bundle_iff.mp hf
  refine ⟨f,G.mem_inducedEdges.mpr ⟨?_,?_⟩,pair⟩
  · apply within
    rw [← pair,unorderedEnds,Sym2.toFinset_mk_eq]
    exact mem_insert_self ..
  · apply within
    rw [← pair,unorderedEnds,Sym2.toFinset_mk_eq]
    exact mem_insert_of_mem (mem_singleton_self _)

theorem component_at_most_two_ends (cap : ∀ v, G.degree v ≤ 2)
    (C : G.bundleSupport.ConnectedComponent) :
    ∑ v ∈ C.supp.toFinset, (2-G.degree v) ≤ 2 := by
  let U := C.supp.toFinset
  have coeU : (U : Set V) = C.supp := by ext v; exact Set.mem_toFinset
  have conn : (G.bundleSupport.induce (U : Set V)).Connected := by
    rw [coeU]
    exact C.connected_toSimpleGraph
  have vertices := conn.card_vert_le_card_edgeSet_add_one
  simp only [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card] at vertices
  have orderU : Fintype.card (↥(U : Set V)) = U.card := Fintype.card_coe U
  rw [orderU] at vertices
  have inside := G.support_edges_le_inducedEdgeCount U
  have total := G.sum_degree_shore U
  change ∑ v ∈ U, (2-G.degree v) ≤ 2
  rw [sum_tsub_distrib _ (fun v _ => cap v)]
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id]
  omega

noncomputable def alternatingEdges (c : E → C) (a b : C) : Finset E :=
  univ.filter fun f => c f = a ∨ c f = b

noncomputable def switchedOutside (c : E → C) (a b : C) (U : Finset V) (f : E) : C :=
  if (G.ends f).1 ∈ U then c f else Equiv.swap a b (c f)

omit [Fintype V] [Fintype E] in
theorem switchedOutside_at (c : E → C) (a b : C) (U : Finset V)
    (closed : ∀ f, c f = a ∨ c f = b → ((G.ends f).1 ∈ U ↔ (G.ends f).2 ∈ U))
    {v : V} {f : E} (inc : G.Incident v f) :
    G.switchedOutside c a b U f = if v ∈ U then c f else Equiv.swap a b (c f) := by
  rcases inc with rfl | rfl
  · rfl
  · by_cases active : c f = a ∨ c f = b
    · simp [switchedOutside,closed f active]
    · have h := not_or.mp active
      simp [switchedOutside,Equiv.swap_apply_of_ne_of_ne h.1 h.2]

omit [Fintype V] [Fintype E] in
theorem switchedOutside_proper {c : E → C} (hc : G.Proper c) (a b : C) (U : Finset V)
    (closed : ∀ f, c f = a ∨ c f = b → ((G.ends f).1 ∈ U ↔ (G.ends f).2 ∈ U)) :
    G.Proper (G.switchedOutside c a b U) := by
  intro v f g fv gv same
  rw [G.switchedOutside_at c a b U closed fv,G.switchedOutside_at c a b U closed gv] at same
  apply hc fv gv
  split_ifs at same
  · exact same
  · exact (Equiv.swap a b).injective same

theorem alternating_component_closed (c : E → C) (a b : C)
    (K : (G.onEdges (alternatingEdges c a b)).bundleSupport.ConnectedComponent)
    (f : E) (active : c f = a ∨ c f = b) :
    (G.ends f).1 ∈ K.supp.toFinset ↔ (G.ends f).2 ∈ K.supp.toFinset := by
  let R := G.onEdges (alternatingEdges c a b)
  let g : alternatingEdges c a b := ⟨f,mem_filter.mpr ⟨mem_univ _,active⟩⟩
  have adj : R.bundleSupport.Adj (G.ends f).1 (G.ends f).2 :=
    (R.edge_mem_bundleSupport _).mpr ⟨g,R.mem_bundle_iff.mpr rfl⟩
  simp only [Set.mem_toFinset]
  exact K.mem_supp_congr_adj adj

omit [Fintype V] in
theorem degree_alternatingEdges {c : E → C} (hc : G.Proper c) {a b : C} (ab : a ≠ b) (v : V) :
    (G.onEdges (alternatingEdges c a b)).degree v =
    (if ∃ f, G.Incident v f ∧ c f = a then 1 else 0) +
    (if ∃ f, G.Incident v f ∧ c f = b then 1 else 0) := by
  let M (i : C) := univ.filter fun f => c f = i
  have ma (i : C) : G.IsMatching (M i) := by
    intro w f g hf hg fv gv
    exact hc fv gv ((mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm)
  have dm (i : C) : (G.onEdges (M i)).degree v = if ∃ f, G.Incident v f ∧ c f = i then 1 else 0 := by
    rw [(ma i).degree_eq G]
    simp [M,and_comm]
  have disjoint : Disjoint (M a) (M b) :=
    disjoint_left.mpr fun f fa fb => ab ((mem_filter.mp fa).2.symm.trans (mem_filter.mp fb).2)
  have edges : alternatingEdges c a b = M a ∪ M b := by ext f; simp [alternatingEdges,M]
  rw [edges,G.degree_onEdges_union disjoint,dm,dm]

end Overfull.V64.Multigraph
