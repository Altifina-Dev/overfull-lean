import Overfull.V64CriticalBlockClasses

/-! The two crossing edges of a quotient cycle and their assigned
near-perfect classes contribute exactly two incidences at every block
vertex, including when both crossing edges enter at the same vertex. -/

namespace Overfull.V64.Multigraph.BoundaryPairing

open Finset
open scoped Classical

variable {V E : Type*} [Fintype E] {G : Multigraph V E} {B : Finset V} {d : ℕ}

noncomputable def visitedClasses (P : G.BoundaryPairing B d) (C : Finset (G.boundaryEdges B)) :
    Finset (G.inducedEdges B) := C.biUnion fun b => P.insideClass (P.boundary b)

theorem visitedClasses_degree (P : G.BoundaryPairing B d) (tight : G.Tight d B)
    (C : Finset (G.boundaryEdges B)) (two : C.card = 2) (v : B) :
    (C.filter (fun b => G.Incident v.val b.val)).card +
      ((G.inducedOn B).onEdges (P.visitedClasses C)).degree v = 2 := by
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp two
  let H := G.inducedOn B
  have separate : Disjoint (P.insideClass (P.boundary a)) (P.insideClass (P.boundary b)) := by
    apply disjoint_left.mpr
    intro e ha hb
    exact ab (P.boundary.injective ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2))
  have union : P.visitedClasses {a,b} = P.insideClass (P.boundary a) ∪ P.insideClass (P.boundary b) := by
    simp [visitedClasses]
  have atClass (t : G.boundaryEdges B) : (H.onEdges (P.insideClass (P.boundary t))).degree v =
      if G.Incident v.val t.val then 0 else 1 := by
    rw [(P.class_matching _).degree_eq]
    change (if ∃ e ∈ P.insideClass (P.boundary t), H.Incident v e then 1 else 0) = _
    have eq := P.boundary_missed_iff tight t v
    rw [H.mem_uncoveredBy] at eq
    by_cases h : G.Incident v.val t.val
    · rw [ite_eq_right (eq.mpr h),ite_eq_left h]
    · have h' := not_not.mp (fun miss => h (eq.mp miss))
      rw [ite_eq_left h',ite_eq_right h]
  rw [union]
  change _ + (H.onEdges (P.insideClass (P.boundary a) ∪ P.insideClass (P.boundary b))).degree v = 2
  have add : (H.onEdges (P.insideClass (P.boundary a) ∪ P.insideClass (P.boundary b))).degree v =
      (H.onEdges (P.insideClass (P.boundary a))).degree v + (H.onEdges (P.insideClass (P.boundary b))).degree v := by
    simp only [H.degree_onEdges,filter_union]
    exact card_union_of_disjoint (separate.mono (filter_subset _ _) (filter_subset _ _))
  rw [add,atClass,atClass]
  by_cases aInc : G.Incident v.val a.val <;> by_cases bInc : G.Incident v.val b.val <;>
    simp [Finset.filter_insert,Finset.filter_singleton,aInc,bInc,ab]

end Overfull.V64.Multigraph.BoundaryPairing
