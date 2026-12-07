import Overfull.V64CriticalDeletionClasses
import Overfull.V64CriticalMatchingSupport

/-! Component parity from a matching on a set of labeled edges. These
identities apply equally to a doubled edge and a longer even cycle. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {G : Overfull.V64.Multigraph V E}

omit [Fintype V] in
theorem reachable_preserves {P : V → Prop} (closed : ∀ e, P (G.ends e).1 ↔ P (G.ends e).2)
    {x y : V} (path : G.bundleSupport.Reachable x y) : P x ↔ P y := by
  obtain ⟨walk⟩ := path
  induction walk with
  | nil => rfl
  | @cons u v w adj _ ih =>
    obtain ⟨e,he⟩ := (G.edge_mem_bundleSupport s(u,v)).mp adj
    have pair := G.unorderedEnds_eq_iff_joins.mp (G.mem_bundle_iff.mp he)
    have link := closed e
    rcases pair with h | h <;> rw [h] at link
    · exact link.trans ih
    · exact link.symm.trans ih

omit [Fintype E] in
theorem component_edges_closed {F : Finset E} (C : (G.onEdges F).bundleSupport.ConnectedComponent)
    {e : E} (he : e ∈ F) : (G.ends e).1 ∈ C.supp.toFinset ↔ (G.ends e).2 ∈ C.supp.toFinset := by
  let g : F := ⟨e,he⟩
  have adj : (G.onEdges F).bundleSupport.Adj (G.ends e).1 (G.ends e).2 :=
    ((G.onEdges F).edge_mem_bundleSupport _).mpr ⟨g,(G.onEdges F).mem_bundle_iff.mpr rfl⟩
  simpa only [Set.mem_toFinset] using C.mem_supp_congr_adj adj

theorem matching_component_count {A F : Finset E} (matchA : G.IsMatching A) (sub : A ⊆ F)
    (C : (G.onEdges F).bundleSupport.ConnectedComponent) :
    (C.supp.toFinset \ G.uncoveredBy A).card = 2*(G.onEdges A).inducedEdgeCount C.supp.toFinset := by
  classical
  let U := C.supp.toFinset
  have zero : ((G.onEdges A).boundaryEdges U).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    have read := ((G.onEdges A).crosses_iff_ends U e).mp (mem_filter.mp he).2
    have closed := component_edges_closed (G := G) C (sub e.property)
    change ((G.ends e.val).1 ∈ U ∨ (G.ends e.val).2 ∈ U) ∧ ¬ _ at read
    change (G.ends e.val).1 ∈ U ↔ (G.ends e.val).2 ∈ U at closed
    tauto
  have sum := (G.onEdges A).sum_degree_shore U
  rw [zero,Nat.add_zero] at sum
  simp_rw [matchA.degree_eq G] at sum
  classical
  have setEq : U \ G.uncoveredBy A = U.filter (fun v => ∃ e ∈ A, G.Incident v e) := by
    ext v
    simp [G.mem_uncoveredBy]
  change (U \ G.uncoveredBy A).card = _
  rw [setEq,card_filter]
  exact sum

theorem component_missing_parity {A F : Finset E} (matchA : G.IsMatching A) (sub : A ⊆ F)
    (C : (G.onEdges F).bundleSupport.ConnectedComponent) :
    C.supp.toFinset.card = 2*(G.onEdges A).inducedEdgeCount C.supp.toFinset +
      (C.supp.toFinset ∩ G.uncoveredBy A).card := by
  have total := card_sdiff_add_card_inter C.supp.toFinset (G.uncoveredBy A)
  rw [matching_component_count matchA sub C] at total
  omega

end Overfull.V64.Multigraph
