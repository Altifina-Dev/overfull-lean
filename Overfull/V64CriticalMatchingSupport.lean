import Overfull.V64CriticalFactors
import Overfull.V64CriticalMatchingExchange
import Overfull.V64SwitchLinks

/-! The mate involution associated to a matching of physical edge copies,
and selection of one original label for each pair of a simple subgraph. -/

namespace Overfull.V64.Multigraph

open Finset CriticalMatching
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E)

omit [Fintype V] in
theorem support_adj_of_joins {u v : V} {e : E} (h : G.Joins u v e) : G.bundleSupport.Adj u v :=
  (G.edge_mem_bundleSupport _).mpr ⟨e,G.mem_bundle_iff.mpr (G.unorderedEnds_eq_iff_joins.mpr h)⟩

theorem pairing_of_matching {M : Finset E} (matching : G.IsMatching M) :
    ∃ N : Pairing G.bundleSupport, (∀ v, N.mate v = v ↔ v ∈ G.uncoveredBy M) ∧
      ∀ e ∈ M, N.mate (G.ends e).1 = (G.ends e).2 := by
  let hit (x : V) := ∃ e ∈ M, G.Incident x e
  let m (x : V) := if h : hit x then G.otherEnd x h.choose else x
  have move (x : V) (e : E) (inM : e ∈ M) (inc : G.Incident x e) : m x = G.otherEnd x e := by
    have H : hit x := ⟨e,inM,inc⟩
    rw [show m x = G.otherEnd x H.choose by simp [m,H]]
    exact congrArg (G.otherEnd x) (matching H.choose_spec.1 inM H.choose_spec.2 inc)
  have fixed (v : V) : m v = v ↔ v ∈ G.uncoveredBy M := by
    rw [G.mem_uncoveredBy]
    by_cases h : hit v
    · obtain ⟨e,he,hv⟩ := h
      rw [move v e he hv]
      exact ⟨fun eq => ((G.otherEnd_ne hv) eq).elim,fun miss => (miss ⟨e,he,hv⟩).elim⟩
    · exact ⟨fun _ => h,fun _ => by simp [m,h]⟩
  refine ⟨⟨m,?_,?_⟩,fixed,?_⟩
  · intro x
    by_cases h : hit x
    · obtain ⟨e,inM,inc⟩ := h
      rw [move x e inM inc,move _ e inM (G.otherEnd_incident x e)]
      exact G.otherEnd_otherEnd inc
    · have eq : m x = x := by simp [m,h]
      rw [eq,eq]
  · intro x ne
    have h : hit x := by by_contra miss; exact ne (by simp [m,miss])
    obtain ⟨e,inM,inc⟩ := h
    rw [move x e inM inc]
    exact G.support_adj_of_joins (G.joins_otherEnd inc)
  · intro e inM
    change m (G.ends e).1 = (G.ends e).2
    rw [move _ e inM (Or.inl rfl)]
    exact G.otherEnd_eq (Or.inl rfl) (Or.inr rfl) (G.loopless e).symm

theorem choose_simple_support (K : SimpleGraph V) (sub : K ≤ G.bundleSupport) :
    ∃ A : Finset E, (∀ e ∈ A, K.Adj (G.ends e).1 (G.ends e).2) ∧
      ∀ v, (G.onEdges A).degree v = K.degree v := by
  let count (p : Sym2 V) := if p ∈ K.edgeSet then 1 else 0
  have cap (p : Sym2 V) : count p ≤ (G.bundle p).card := by
    by_cases inK : p ∈ K.edgeSet
    · exact (show count p = 1 by simp [count,inK]) ▸
        card_pos.mpr ((G.edge_mem_bundleSupport p).mp (SimpleGraph.edgeSet_mono sub inK))
    · simp [count,inK]
  obtain ⟨A,hA⟩ := G.partition_edge_copies count cap
  have inK (e : E) (he : e ∈ A) : G.unorderedEnds e ∈ K.edgeSet := by
    have hit : ⟨e,he⟩ ∈ (G.onEdges A).bundle (G.unorderedEnds e) := (G.onEdges A).mem_bundle_iff.mpr rfl
    have p := card_pos.mpr ⟨_,hit⟩
    rw [(hA _).1] at p
    by_contra no
    simp [count,no] at p
  have kept : (G.onEdges A).bundleSupport ≤ K := by
    intro x y xy
    obtain ⟨e,hit⟩ := ((G.onEdges A).edge_mem_bundleSupport s(x,y)).mp xy
    have eq : G.unorderedEnds e.val = s(x,y) := (G.onEdges A).mem_bundle_iff.mp hit
    change s(x,y) ∈ K.edgeSet
    rw [← eq]
    exact inK e.val e.property
  refine ⟨A,inK,?_⟩
  intro v
  rw [(G.onEdges A).degree_by_bundle_on K kept]
  calc (∑ p ∈ K.incidenceFinset v, ((G.onEdges A).bundle p).card) = ∑ _p ∈ K.incidenceFinset v, 1 := by
         apply sum_congr rfl
         intro p hp
         rw [(hA _).1]
         simp [count,(SimpleGraph.mem_incidenceFinset.mp hp).1]
       _ = _ := by simp

end Overfull.V64.Multigraph
