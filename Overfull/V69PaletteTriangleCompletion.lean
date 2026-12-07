import Overfull.ReserveTriangles

/-! The bounded-degree completion by allowed triangles (v69, Lemma 5.7). -/

namespace Overfull.V69.Palette
open Finset SimpleGraph Overfull.Reserve
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem triangle_incidence_le (e : Sym2 V) (z v : V)
    (simple : ¬e.IsDiag) (outside : z ∉ e.toFinset) :
    (atVertex (insert e (sides Sym2.toFinset e z)) v).card ≤ 2 := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have ab : a ≠ b := by simpa using simple
    have za : z ≠ a ∧ z ≠ b := by simpa using outside
    change ((insert s(a,b) ((s(a,b)).toFinset.image (fun x => s(x,z)))).filter
      (fun f => v ∈ f)).card ≤ 2
    rw [Sym2.toFinset_mk_eq]
    by_cases A : v = a <;> by_cases B : v = b <;> by_cases Z : v = z <;>
      simp_all [Finset.filter_insert, Finset.filter_singleton, Sym2.mem_iff] <;>
      exact Finset.card_le_two

omit [Fintype V] in
private theorem degree_union (S : Finset (Sym2 V)) (tip : Sym2 V → V) (d q : ℕ)
    (simple : ∀ e ∈ S, ¬e.IsDiag) (outside : ∀ e ∈ S, tip e ∉ e.toFinset)
    (deg : ∀ v, (atVertex S v).card ≤ d)
    (cap : ∀ v, (S.filter (fun e => tip e = v)).card ≤ q) (v : V) :
    (atVertex (S.biUnion (triangleAt tip)) v).card ≤ 2*d + 2*q := by
  let I := atVertex S v ∪ S.filter (fun e => tip e = v)
  have old {e : Sym2 V} (he : e ∈ I) : e ∈ S := by
    rcases mem_union.mp he with h | h <;> exact (mem_filter.mp h).1
  have sub : atVertex (S.biUnion (triangleAt tip)) v ⊆
      I.biUnion (fun e => atVertex (triangleAt tip e) v) := by
    intro f hf
    obtain ⟨hf,hv⟩ := mem_filter.mp hf
    obtain ⟨e,he,inside⟩ := mem_biUnion.mp hf
    refine mem_biUnion.mpr ⟨e,?_,mem_filter.mpr ⟨inside,hv⟩⟩
    rcases mem_insert.mp inside with rfl | pair
    · exact mem_union_left _ (mem_filter.mpr ⟨he,hv⟩)
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp pair
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨he,Sym2.mem_toFinset.mp hu⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨he,rfl⟩)
  have inc (e) (he : e ∈ I) := triangle_incidence_le e (tip e) v
    (simple e (old he)) (outside e (old he))
  have bound : I.card ≤ d+q := (card_union_le _ _).trans (Nat.add_le_add (deg v) (cap v))
  exact ((card_le_card sub).trans (card_biUnion_le_card_mul _ _ 2 inc)).trans (by omega)

/-- Each eligible third vertex represents one allowed triangle on the target
edge. The returned triangles cover every edge of `J`, use their two other
edges in `D`, and have maximum degree at most `2*J.maxDegree+2*τ`. -/
theorem triangle_completion (J D : SimpleGraph V) [DecidableRel J.Adj] [DecidableRel D.Adj]
    (allowed : Finset (Sym2 V) → Prop) (τ : ℕ) (hτ : 0 < τ)
    (disj : Disjoint J.edgeFinset D.edgeFinset)
    (many : ∀ e ∈ J.edgeFinset, J.edgeFinset.card / τ + 2*J.maxDegree + 4*τ <
      (univ.filter (fun z : V => z ∉ e.toFinset ∧ sides Sym2.toFinset e z ⊆ D.edgeFinset ∧
        allowed (insert e (sides Sym2.toFinset e z)))).card) :
    ∃ tip : Sym2 V → V,
      (∀ e ∈ J.edgeFinset, allowed (triangleAt tip e) ∧ (triangleAt tip e).card = 3 ∧
        sides Sym2.toFinset e (tip e) ⊆ D.edgeFinset) ∧
      (J.edgeFinset : Set (Sym2 V)).PairwiseDisjoint (triangleAt tip) ∧
      J.edgeFinset ⊆ J.edgeFinset.biUnion (triangleAt tip) ∧
      ∀ v, (atVertex (J.edgeFinset.biUnion (triangleAt tip)) v).card ≤ 2*J.maxDegree + 2*τ := by
  let candidates (e : Sym2 V) := univ.filter (fun z : V => z ∉ e.toFinset ∧
    sides Sym2.toFinset e z ⊆ D.edgeFinset ∧ allowed (insert e (sides Sym2.toFinset e z)))
  have deg (v : V) : (atVertex J.edgeFinset v).card ≤ J.maxDegree := by
    have eq : atVertex J.edgeFinset v = J.incidenceFinset v := by
      ext e
      simp [atVertex,mem_incidenceFinset,SimpleGraph.incidenceSet]
    rw [eq,card_incidenceFinset_eq_degree]
    exact J.degree_le_maxDegree v
  have simple (e : Sym2 V) (he : e ∈ J.edgeFinset) :=
    J.not_isDiag_of_mem_edgeSet (J.mem_edgeFinset.mp he)
  obtain ⟨tip,good,cap,separate⟩ := pack_from_reserve J.edgeFinset D.edgeFinset candidates
    J.maxDegree τ hτ disj simple (fun v => by simpa [atVertex] using deg v)
    (fun e _ z hz => ⟨(mem_filter.mp hz).2.1,(mem_filter.mp hz).2.2.1⟩)
    (fun e he => by have h := many e he; change _ < (candidates e).card at h; omega)
  exact ⟨tip,fun e he => ⟨(mem_filter.mp (good e he).1).2.2.2,(good e he).2.2.2,
    (good e he).2.2.1⟩,separate,fun e he => mem_biUnion.mpr ⟨e,he,mem_insert_self ..⟩,
    degree_union _ tip _ τ simple (fun e he => (good e he).2.1) deg cap⟩

end Overfull.V69.Palette
