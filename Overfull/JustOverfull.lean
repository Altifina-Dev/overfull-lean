import Overfull.Critical

/-! The critical-graph counting argument of Corollary 1.4. -/

namespace Overfull

open SimpleGraph Finset

private theorem delete_single_lt {V : Type*} (G : SimpleGraph V) {e : Sym2 V}
    (he : e ∈ G.edgeSet) : G.deleteEdges {e} < G := by
  apply lt_of_le_of_ne (G.deleteEdges_le _)
  intro eq
  have bad : e ∈ (G.deleteEdges {e}).edgeSet := SimpleGraph.edgeSet_mono eq.ge he
  simp [SimpleGraph.edgeSet_deleteEdges] at bad

private theorem univ_edges {V : Type*} [Fintype V] (G : SimpleGraph V) :
    inducedEdgeCount G univ = Nat.card G.edgeSet := by
  calc
    _ = Nat.card (G.induce (Set.univ : Set V)).edgeSet :=
      congrArg (fun S : Set V => Nat.card (G.induce S).edgeSet) Finset.coe_univ
    _ = _ := Nat.card_congr (SimpleGraph.induceUnivIso G).mapEdgeSet

/-- In a critical graph without isolated vertices every overfull set spans.
Deleting an edge incident with a vertex outside the set would preserve
its internal edges and make it colorable, violating the matching bound. -/
theorem critical_overfull_spans {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ)
    (minimal : EdgeMinimal G d) (neighbor : ∀ v, ∃ w, G.Adj v w)
    (X : Finset V) (over : d * (X.card / 2) < inducedEdgeCount G X) : X = univ := by
  classical
  apply Finset.eq_univ_iff_forall.mpr
  intro v
  by_contra hv
  obtain ⟨w, h⟩ := neighbor v
  let K := G.deleteEdges {s(v,w)}
  have hc := minimal.2 K (delete_single_lt G h)
  have same : K.induce (X : Set V) = G.induce (X : Set V) := by
    ext a b
    change (G.deleteEdges {s(v,w)}).Adj a.val b.val ↔ G.Adj a.val b.val
    refine ⟨fun h => (SimpleGraph.deleteEdges_adj.mp h).1, fun hab => ?_⟩
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hab, ?_⟩
    intro eq
    have mem : v ∈ s(a.val,b.val) := Set.mem_singleton_iff.mp eq ▸ Sym2.mem_mk_left v w
    rcases Sym2.mem_iff.mp mem with he | he
    · exact hv (he ▸ a.property)
    · exact hv (he ▸ b.property)
  have upper := inducedEdgeCount_le_of_colorable hc X
  unfold inducedEdgeCount at upper over
  rw [same] at upper
  exact (not_lt_of_ge upper) over

/-- The conclusion of Corollary 1.4 once the characterization supplies
an odd overfull set. It holds for every palette size and every order. -/
theorem critical_just_overfull_of_odd_set {V : Type*} [Fintype V]
    (G : SimpleGraph V) (d : ℕ) (minimal : EdgeMinimal G d)
    (neighbor : ∀ v, ∃ w, G.Adj v w)
    (witness : ∃ X : Finset V, Odd X.card ∧ d * (X.card / 2) < inducedEdgeCount G X) :
    Odd (Fintype.card V) ∧ Nat.card G.edgeSet = d * (Fintype.card V / 2) + 1 := by
  classical
  obtain ⟨X, hodd, hover⟩ := witness
  have hX := critical_overfull_spans G d minimal neighbor X hover
  subst X
  rw [Finset.card_univ] at hodd hover
  rw [univ_edges, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at hover
  obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hover)
  let K := G.deleteEdges ({e} : Finset (Sym2 V))
  have hlt : K < G := by
    simpa only [K, Finset.coe_singleton] using delete_single_lt G (SimpleGraph.mem_edgeFinset.mp he)
  have hc := minimal.2 K hlt
  have upper := inducedEdgeCount_le_of_colorable hc (univ : Finset V)
  rw [univ_edges, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet, Finset.card_univ] at upper
  have rem : K.edgeFinset = G.edgeFinset.erase e := by
    simp only [K, G.edgeFinset_deleteEdges, Finset.sdiff_singleton_eq_erase]
  rw [rem, Finset.card_erase_of_mem he] at upper
  refine ⟨hodd, ?_⟩
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  omega

end Overfull
