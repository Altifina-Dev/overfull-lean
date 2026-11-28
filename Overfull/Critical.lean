import Overfull.Statements
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Order.Preorder.Finite

/-! Edge-minimal counterexamples and the passage to their nonisolated vertices. -/

namespace Overfull

open SimpleGraph

variable {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W} {k : ℕ}

/-- Each induced edge of a subgraph injects into the edges induced on the
image vertices of its host. -/
theorem inducedEdgeCount_le_map (f : H.Copy G) (X : Finset V) :
    inducedEdgeCount H X ≤ inducedEdgeCount G (X.map f.toEmbedding) := by
  classical
  let inc : (H.induce (X : Set V)).Copy
      (G.induce ((X.map f.toEmbedding : Finset W) : Set W)) := {
    toHom := {
      toFun := fun v => ⟨f v.val, Finset.mem_map_of_mem _ v.property⟩
      map_rel' := fun h => f.toHom.map_rel h }
    injective' := fun a b h => Subtype.ext (f.injective (congrArg Subtype.val h)) }
  exact Nat.card_le_card_of_injective _ inc.mapEdgeSet.injective

theorem noOverfull_of_copy (f : H.Copy G) (h : NoOverfull G k) : NoOverfull H k := by
  intro X
  simpa using (inducedEdgeCount_le_map f X).trans (h _)

theorem noOddOverfull_of_copy (f : H.Copy G) (h : NoOddOverfull G k) :
    NoOddOverfull H k := by
  intro X ho
  simpa using (inducedEdgeCount_le_map f X).trans (h _ (by simpa using ho))

/-- Edge minimality at the fixed palette size `k`. The strict order deletes
at least one edge while retaining the vertex labels. -/
def EdgeMinimal (H : SimpleGraph V) (k : ℕ) : Prop :=
  ¬H.lineGraph.Colorable k ∧ ∀ K : SimpleGraph V, K < H → K.lineGraph.Colorable k

theorem exists_edgeMinimal [Finite V] (h : ¬H.lineGraph.Colorable k) :
    ∃ K ≤ H, EdgeMinimal K k := by
  classical
  let bad : Set (SimpleGraph V) := {K | K ≤ H ∧ ¬K.lineGraph.Colorable k}
  obtain ⟨K, hK⟩ := bad.toFinite.exists_minimal (show bad.Nonempty from ⟨H, le_rfl, h⟩)
  have hprop : K ≤ H ∧ ¬K.lineGraph.Colorable k := hK.prop
  refine ⟨K, hprop.1, hprop.2, fun J hJ => ?_⟩
  by_contra hbad
  exact hK.not_lt (show J ∈ bad from ⟨hJ.le.trans hprop.1, hbad⟩) hJ

/-- The line graph of the support-induced graph is isomorphic to the original
line graph. Removing isolated vertices preserves all edges and incidences. -/
noncomputable def supportLineIso [Fintype V] (H : SimpleGraph V) :
    (H.induce H.support).lineGraph ≃g H.lineGraph := by
  classical
  let f := (Copy.induce H H.support).toLineGraphEmbedding
  apply RelIso.ofSurjective f
  apply ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, ?_⟩).surjective
  rw [SimpleGraph.card_edgeSet, SimpleGraph.card_edgeSet, H.card_edgeFinset_induce_support]

theorem edgeMinimal_on_support [Fintype V] (hm : EdgeMinimal H k) :
    EdgeMinimal (H.induce H.support) k := by
  classical
  constructor
  · exact fun hc => hm.1 (hc.of_hom (supportLineIso H).symm.toHom)
  · intro K hK
    have hstrict : K.spanningCoe < H := by
      have hle := SimpleGraph.map_monotone (Function.Embedding.subtype (· ∈ H.support))
      have h₁ : K.spanningCoe ≤ (H.induce H.support).spanningCoe := hle hK.le
      calc
        K.spanningCoe < (H.induce H.support).spanningCoe :=
          lt_of_le_of_ne h₁ (fun e => hK.ne (SimpleGraph.map_injective _ e))
        _ = H := H.spanningCoe_induce_support
    have hc := hm.2 K.spanningCoe hstrict
    let f := (Copy.induce K.spanningCoe H.support).toLineGraphEmbedding
    have transfer : (K.spanningCoe.induce H.support).lineGraph.Colorable k := hc.of_hom f.toHom
    have heq : K.spanningCoe.induce H.support = K := SimpleGraph.induce_spanningCoe
    exact heq ▸ transfer

theorem supportGraph_has_neighbor (H : SimpleGraph V) (v : H.support) :
    ∃ w, (H.induce H.support).Adj v w := by
  obtain ⟨w, hw⟩ := v.property
  exact ⟨⟨w, hw.right_mem_support⟩, hw⟩

/-- In the absence of isolated vertices, a proper subgraph always omits an
edge. This also permits deletions of vertices. -/
theorem EdgeMinimal.colorable_proper_subgraph (hm : EdgeMinimal H k)
    (hn : ∀ v, ∃ w, H.Adj v w) (J : H.Subgraph) (hj : J < ⊤) :
    J.coe.lineGraph.Colorable k := by
  have hlt : J.spanningCoe < H := by
    refine lt_of_le_of_ne J.spanningCoe_le fun he => hj.ne ?_
    apply SimpleGraph.Subgraph.ext
    · apply Set.eq_univ_of_forall
      intro v
      obtain ⟨w, hw⟩ := hn v
      exact J.edge_vert (he.ge hw)
    · exact congrArg SimpleGraph.Adj he
  exact (hm.2 _ hlt).of_hom J.coeEmbeddingSpanningCoe.toCopy.toLineGraphEmbedding.toHom

/-- Reinstating one edge uses just one fresh colour. Thus an edge-minimal
failure has chromatic index exactly `k + 1`. -/
theorem EdgeMinimal.chromaticIndex (hm : EdgeMinimal H k) :
    H.lineGraph.chromaticNumber = (k : ℕ∞) + 1 := by
  classical
  apply SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
  refine ⟨?_, hm.1⟩
  cases isEmpty_or_nonempty H.edgeSet with
  | inl he => exact SimpleGraph.Colorable.of_isEmpty _
  | inr he =>
    let e : H.edgeSet := he.some
    let K := H.deleteEdges {e.val}
    have omitted : e.val ∉ K.edgeSet := by simp [K, H.edgeSet_deleteEdges]
    have hlt : K < H := lt_of_le_of_ne (H.deleteEdges_le _) fun h =>
      omitted (SimpleGraph.edgeSet_mono h.ge e.property)
    obtain ⟨C⟩ := hm.2 _ hlt
    let rest (a : H.edgeSet) (ha : a ≠ e) : K.edgeSet :=
      ⟨a.val, by simpa [K, H.edgeSet_deleteEdges, a.property] using
        (show a.val ≠ e.val from fun h => ha (Subtype.ext h))⟩
    let color (a : H.edgeSet) : Fin (k + 1) :=
      if h : a = e then Fin.last k else (C (rest a h)).castSucc
    refine ⟨SimpleGraph.Coloring.mk color ?_⟩
    intro a b hab
    obtain ⟨hne, v, hva, hvb⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hab
    by_cases ha : a = e <;> by_cases hb : b = e
    · exact (hne (ha.trans hb.symm)).elim
    · simpa [color, ha, hb] using (Fin.castSucc_lt_last (C (rest b hb))).ne'
    · simp [color, ha, hb]
    · have hne' : rest a ha ≠ rest b hb := fun h =>
        hne (Subtype.ext (congrArg (fun x : K.edgeSet => x.val) h))
      have hh := C.valid (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne', v, hva, hvb⟩)
      simpa [color, ha, hb] using hh

open scoped Classical in
/-- The sole use of Vizing's upper bound in the extraction is to rule out
a degree drop. This formulation accepts that exact consequence. -/
theorem colorable_of_critical_case [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (oddBounds : NoOddOverfull G G.maxDegree)
    (degreeDrop : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H ≤ G → H.maxDegree < G.maxDegree →
      H.lineGraph.Colorable G.maxDegree)
    (criticalCase : ∀ (S : Set V) [Fintype S] (K : SimpleGraph S) [DecidableRel K.Adj],
      (∀ v, ∃ w, K.Adj v w) → K.maxDegree = G.maxDegree →
      NoOddOverfull K G.maxDegree → EdgeMinimal K G.maxDegree →
      K.lineGraph.chromaticNumber = (G.maxDegree : ℕ∞) + 1 → False) :
    G.lineGraph.Colorable G.maxDegree := by
  classical
  by_contra hg
  obtain ⟨H, hle, hmin⟩ := exists_edgeMinimal hg
  have hdeg : H.maxDegree = G.maxDegree := by
    apply (SimpleGraph.maxDegree_mono hle).eq_of_not_lt
    exact fun hlt => hmin.1 (degreeDrop H hle hlt)
  have hsupport := edgeMinimal_on_support hmin
  let f := (Copy.ofLE H G hle).comp (Copy.induce H H.support)
  exact criticalCase _ _ (supportGraph_has_neighbor H)
    ((H.maxDegree_induce_of_support_subset (s := H.support) .rfl).trans hdeg)
    (noOddOverfull_of_copy f oddBounds) hsupport hsupport.chromaticIndex

open scoped Classical in
theorem degreeDrop_of_vizing [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (vizing : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H ≤ G →
      H.lineGraph.Colorable (H.maxDegree + 1))
    (H : SimpleGraph V) (hle : H ≤ G) (hlt : H.maxDegree < G.maxDegree) :
    H.lineGraph.Colorable G.maxDegree :=
  (vizing H hle).mono hlt

/-- A sufficiently large critical case implies the full statement of
Theorem 1.1. The order of the support graph is between its maximum degree
plus one and the order of the original graph. -/
theorem generalCharacterization_of_critical_case {m₀ : ℕ}
    (degreeDrop : ∀ (n : ℕ) (G H : SimpleGraph (Fin n))
      [DecidableRel G.Adj] [DecidableRel H.Adj], H ≤ G →
      H.maxDegree < G.maxDegree → H.lineGraph.Colorable G.maxDegree)
    (criticalCase : ∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
      m₀ ≤ Fintype.card W → 2 * ((Fintype.card W - 1) / 8) ≤ K.maxDegree →
      NoOddOverfull K K.maxDegree → K.lineGraph.chromaticNumber = (K.maxDegree : ℕ∞) + 1 →
      (∀ J : K.Subgraph, J < ⊤ → J.coe.lineGraph.Colorable K.maxDegree) → False) :
    GeneralCharacterization := by
  classical
  refine ⟨8 * (m₀ + 1) + 1, by omega, ?_⟩
  intro n hn G _ hdegree
  constructor
  · exact noOverfull_of_chromaticIndex_eq_maxDegree G
  · intro bound
    apply (chromaticIndex_eq_maxDegree_iff G).mpr
    apply colorable_of_critical_case G (fun X _ => bound X)
    · intro H _ hsub hlt
      exact degreeDrop n G H hsub hlt
    · intro S _ K _ neigh heq oddBounds minimal index
      cases isEmpty_or_nonempty S with
      | inl he => exact minimal.1 (SimpleGraph.Colorable.of_isEmpty _)
      | inr he =>
        have hup : Fintype.card S ≤ n := by
          simpa only [Fintype.card_fin] using
            Fintype.card_le_of_injective (Subtype.val : S → Fin n) Subtype.val_injective
        have hlo := K.maxDegree_lt_card_verts
        rw [← heq] at oddBounds minimal index
        exact criticalCase S K (by omega) (by omega) oddBounds index
          (minimal.colorable_proper_subgraph neigh)

end Overfull
