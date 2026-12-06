import Overfull.V64ApplicationsTransport
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Translating assigned multiplicities on unordered pairs into a
partition of the original edge labels, with the original vertex degrees. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (G : Overfull.V64.Multigraph V E)

noncomputable def bundleSupport : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {p | (G.bundle p).Nonempty}

omit [Fintype V] [DecidableEq V] in
theorem mem_bundle_iff {e : E} {p : Sym2 V} : e ∈ G.bundle p ↔ G.unorderedEnds e = p := by
  simp [bundle]

omit [Fintype V] [DecidableEq V] in
theorem edge_mem_bundleSupport (p : Sym2 V) :
    p ∈ G.bundleSupport.edgeSet ↔ (G.bundle p).Nonempty := by
  rw [bundleSupport, SimpleGraph.edgeSet_fromEdgeSet]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨e, he⟩ := h
  have eq := (mem_filter.mp he).2
  change G.unorderedEnds e = p at eq
  subst p
  exact G.loopless e

theorem degree_by_bundle (x : V) :
    G.degree x = ∑ p ∈ G.bundleSupport.incidenceFinset x, (G.bundle p).card := by
  let S := G.incidentEdges x
  have inc (e : E) (he : e ∈ S) : G.unorderedEnds e ∈ G.bundleSupport.incidenceFinset x := by
    apply SimpleGraph.mem_incidenceFinset.mpr
    refine ⟨(G.edge_mem_bundleSupport _).mpr ⟨e, G.mem_bundle_iff.mpr rfl⟩, ?_⟩
    exact G.incident_iff_mem_unorderedEnds.mp (G.mem_incidentEdges.mp he)
  have counts := card_eq_sum_card_fiberwise inc
  apply counts.trans
  apply sum_congr rfl
  intro p hp
  have hx : x ∈ p := (SimpleGraph.mem_incidenceFinset.mp hp).2
  congr 1
  ext e
  simp only [S, mem_filter, G.mem_incidentEdges, bundle, mem_univ, true_and]
  exact ⟨And.right, fun eq => ⟨G.incident_iff_mem_unorderedEnds.mpr (eq ▸ hx), eq⟩⟩

theorem degree_by_bundle_on (H : SimpleGraph V) [DecidableRel H.Adj]
    (sub : G.bundleSupport ≤ H) (x : V) :
    G.degree x = ∑ p ∈ H.incidenceFinset x, (G.bundle p).card := by
  rw [G.degree_by_bundle]
  apply sum_subset
  · intro p hp
    have h := SimpleGraph.mem_incidenceFinset.mp hp
    exact SimpleGraph.mem_incidenceFinset.mpr ⟨SimpleGraph.edgeSet_mono sub h.1, h.2⟩
  · intro p hp notin
    apply Finset.card_eq_zero.mpr
    apply Finset.not_nonempty_iff_eq_empty.mp
    exact fun h => notin (SimpleGraph.mem_incidenceFinset.mpr ⟨(G.edge_mem_bundleSupport p).mpr h,
      (SimpleGraph.mem_incidenceFinset.mp hp).2⟩)

omit [Fintype V] [DecidableEq V] in
theorem restricted_bundle (F : Finset E) (p : Sym2 V) :
    ((G.onEdges F).bundle p).card = (F ∩ G.bundle p).card := by
  have eq : (G.onEdges F).bundle p = (G.bundle p).subtype (· ∈ F) := by
    ext e
    simp only [bundle, mem_filter, mem_univ, true_and, mem_subtype]
    rfl
  rw [eq, card_subtype]
  congr 1
  ext
  simp [and_comm]

omit [Fintype V] [DecidableEq V] in
theorem restricted_support_le (F : Finset E) :
    (G.onEdges F).bundleSupport ≤ G.bundleSupport := by
  rw [← SimpleGraph.edgeSet_subset_edgeSet]
  intro p hp
  apply (G.edge_mem_bundleSupport p).mpr
  obtain ⟨e, he⟩ := ((G.onEdges F).edge_mem_bundleSupport p).mp hp
  exact ⟨e.val, G.mem_bundle_iff.mpr ((G.onEdges F).mem_bundle_iff.mp he)⟩

omit [DecidableEq V] in
/-- Every target multiplicity between zero and the size of its bundle
is attainable simultaneously on physical edge labels. -/
theorem partition_edge_copies (a : Sym2 V → ℕ) (cap : ∀ p, a p ≤ (G.bundle p).card) :
    ∃ F : Finset E, ∀ p, ((G.onEdges F).bundle p).card = a p ∧
      ((G.onEdges Fᶜ).bundle p).card = (G.bundle p).card-a p := by
  classical
  choose pieces sub counts using fun p => Finset.exists_subset_card_eq (cap p)
  let F := univ.biUnion pieces
  have inter (p : Sym2 V) : F ∩ G.bundle p = pieces p := by
    ext e
    constructor
    · intro he
      obtain ⟨q, _, heq⟩ := mem_biUnion.mp (mem_inter.mp he).1
      have hq := G.mem_bundle_iff.mp (sub q heq)
      have hp := G.mem_bundle_iff.mp (mem_inter.mp he).2
      have eq : q = p := hq.symm.trans hp
      exact eq ▸ heq
    · intro h
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨p, mem_univ _, h⟩, sub p h⟩
  refine ⟨F, fun p => ?_⟩
  rw [G.restricted_bundle, G.restricted_bundle, inter, counts]
  refine ⟨rfl, ?_⟩
  have eq : Fᶜ ∩ G.bundle p = G.bundle p \ F := by ext; simp [and_comm]
  have remain := card_sdiff_add_card_inter (G.bundle p) F
  rw [inter_comm, inter, counts] at remain
  rw [eq]
  omega

end Overfull.V64.Multigraph
