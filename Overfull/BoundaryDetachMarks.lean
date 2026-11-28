import Overfull.BoundaryDetachCuts
import Mathlib.Tactic.SplitIfs

/-! Several marked copies of the same original vertex can be charged
together to its original cut incidences. -/

namespace Overfull.BoundaryDetach.Plan

open Finset SimpleGraph
open scoped Classical
open private inventory crossing crosses from Overfull.BoundaryDetachCuts

variable {V : Type*} [Fintype V] [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj]
    (D : BoundaryDetach.Plan J)

/-- An actual family of distinct detached edges gives equally many distinct
original unordered edges, with all touched marks carried to their parents. -/
theorem project_marked (R : Finset D.edges) (E : Finset (D.graph R).edgeSet) (M : Finset D.Vertex)
    (touch : ∀ e∈E,∃ v∈M,v∈e.val) :
    ∃ F : Finset (Sym2 V),F⊆J.edgeFinset ∧ F.card=E.card ∧
      ∀ e∈F,∃ u∈M.image D.parent,u∈e := by
  classical
  let m : (D.graph R).edgeSet ↪ Sym2 V := (D.edgeEquiv R).symm.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨E.map m,?_,card_map m,?_⟩
  · intro e he
    obtain ⟨w,_,rfl⟩ := mem_map.mp he
    exact mem_edgeFinset.mpr ((D.edgeEquiv R).symm w).property
  · intro e he
    obtain ⟨w,hw,rfl⟩ := mem_map.mp he
    obtain ⟨x,hx,hit⟩ := touch w hw
    refine ⟨D.parent x,mem_image_of_mem _ hx,D.parent_mem R ((D.edgeEquiv R).symm w) x ?_⟩
    rw [←D.edge_val R,(D.edgeEquiv R).apply_symm_apply]
    exact hit

omit [Fintype V] [DecidableRel J.Adj] in
private theorem parent_distinct (R : Finset D.edges) (e : J.edgeSet) {v w : D.Vertex}
    (ve : v∈D.physical R e) (we : w∈D.physical R e) (equal : D.parent v=D.parent w) : v=w := by
  let p := D.physical R e
  have mapped : s(D.parent p.out.1,D.parent p.out.2)=e.val :=
    (congrArg (fun q : Sym2 D.Vertex => q.map D.parent) p.out_eq).trans (D.projected R e)
  have distinct : D.parent p.out.1≠D.parent p.out.2 := by
    apply SimpleGraph.Adj.ne (G := J)
    change s(D.parent p.out.1,D.parent p.out.2)∈J.edgeSet
    rw [mapped]
    exact e.property
  change v∈p at ve
  change w∈p at we
  rw [←p.out_eq] at ve we
  rcases Sym2.mem_iff.mp ve with rfl|rfl <;> rcases Sym2.mem_iff.mp we with rfl|rfl
  · rfl
  · exact (distinct equal).elim
  · exact (distinct equal.symm).elim
  · rfl

private theorem total_marks {W E : Type*} [Fintype W] [DecidableEq W] [Fintype E] (H : SimpleGraph W) [DecidableRel H.Adj]
    (F : E ≃ H.edgeSet) (S M : Finset W) :
    (∑ v∈M, ((graphCutEdges H S).filter (fun e => v∈e)).card)=
      ∑ e : E, if crossing S (F e).val then (M.filter (fun v => v∈(F e).val)).card else 0 := by
  classical
  have one (v : W) : ((graphCutEdges H S).filter (fun e => v∈e)).card =
      ∑ e : E, if crossing S (F e).val ∧ v∈(F e).val then 1 else 0 := by
    change ((H.edgeFinset.filter (crossing S)).filter _).card=_
    rw [filter_filter,inventory _ F,card_filter]
  simp only [one]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  split_ifs with cut
  · rw [card_filter]
    apply sum_congr rfl
    intro v _
    split_ifs with both hit hit
    · rfl
    · exact (hit both.2).elim
    · exact (both ⟨cut,hit⟩).elim
    · rfl
  · apply sum_eq_zero
    intro v _
    exact ite_eq_right (fun both => cut both.1)

/-- The sum over all physical marks is dominated by the sum over their
distinct parents; the latter set has at most as many marks. -/
theorem marked_cut (R : Finset D.edges) (S : Finset V) (M : Finset D.Vertex) :
    (∑ v∈M, ((graphCutEdges (D.graph R) (D.pull S)).filter fun e => v∈e).card) ≤
      ∑ v∈M.image D.parent, ((graphCutEdges J S).filter fun e => v∈e).card := by
  classical
  rw [total_marks _ (D.edgeEquiv R),total_marks _ (Equiv.refl J.edgeSet)]
  apply sum_le_sum
  intro e _
  by_cases cut : crossing S e.val
  · have yes : crossing (D.pull S) ((D.edgeEquiv R) e).val := (crosses D R S e).mpr cut
    have before : crossing S ((Equiv.refl J.edgeSet) e).val := cut
    rw [ite_eq_left yes,ite_eq_left before]
    apply card_le_card_of_injOn D.parent
    · intro v hv
      obtain ⟨vm,ve⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_image_of_mem _ vm,D.parent_mem R e v ve⟩
    · intro x hx y hy same
      exact parent_distinct D R e (mem_filter.mp hx).2 (mem_filter.mp hy).2 same
  · have no : ¬crossing (D.pull S) ((D.edgeEquiv R) e).val := fun h => cut ((crosses D R S e).mp h)
    have before : ¬crossing S ((Equiv.refl J.edgeSet) e).val := cut
    rw [ite_eq_right no,ite_eq_right before]

end Overfull.BoundaryDetach.Plan
