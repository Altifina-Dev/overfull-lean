import Overfull.V64ContractionCounts

/-! Copies between two vertex sets and the edge cut of a disjoint union. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype E] (G : Multigraph V E)

/-- The copies with one end in each of the two sets. -/
noncomputable def edgesBetween (X Y : Finset V) : Finset E :=
  univ.filter fun e => ((G.ends e).1 ∈ X ∧ (G.ends e).2 ∈ Y) ∨ ((G.ends e).1 ∈ Y ∧ (G.ends e).2 ∈ X)

theorem mem_edgesBetween {X Y : Finset V} {e : E} :
    e ∈ G.edgesBetween X Y ↔
      ((G.ends e).1 ∈ X ∧ (G.ends e).2 ∈ Y) ∨ ((G.ends e).1 ∈ Y ∧ (G.ends e).2 ∈ X) := by
  simp [edgesBetween]

theorem edgesBetween_comm (X Y : Finset V) : G.edgesBetween X Y = G.edgesBetween Y X := by
  ext e
  rw [mem_edgesBetween,mem_edgesBetween]
  exact or_comm

theorem boundaryEdges_compl [Fintype V] (X : Finset V) : G.boundaryEdges Xᶜ = G.boundaryEdges X := by
  ext e
  simp only [boundaryEdges,mem_filter,mem_univ,true_and,crosses_iff_ends,mem_compl]
  tauto

theorem inducedEdgeCount_union {X Y : Finset V} (dis : Disjoint X Y) :
    G.inducedEdgeCount (X ∪ Y) =
      G.inducedEdgeCount X + G.inducedEdgeCount Y + (G.edgesBetween X Y).card := by
  have split : G.inducedEdges (X ∪ Y) =
      (G.inducedEdges X ∪ G.inducedEdges Y) ∪ G.edgesBetween X Y := by
    ext e
    simp only [mem_inducedEdges,mem_union,mem_edgesBetween]
    tauto
  have d1 : Disjoint (G.inducedEdges X) (G.inducedEdges Y) := by
    rw [disjoint_left]
    intro e hx hy
    exact disjoint_left.mp dis (G.mem_inducedEdges.mp hx).1 (G.mem_inducedEdges.mp hy).1
  have d2 : Disjoint (G.inducedEdges X ∪ G.inducedEdges Y) (G.edgesBetween X Y) := by
    rw [disjoint_left]
    intro e h hc
    rw [mem_union,mem_inducedEdges,mem_inducedEdges] at h
    rw [mem_edgesBetween] at hc
    rcases h with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases hc with ⟨c,d⟩ | ⟨c,d⟩
    · exact disjoint_left.mp dis b d
    · exact disjoint_left.mp dis a c
    · exact disjoint_left.mp dis c a
    · exact disjoint_left.mp dis d b
  unfold inducedEdgeCount
  rw [split,card_union_of_disjoint d2,card_union_of_disjoint d1]

/-- Copies between two disjoint sets leave the cut of their union. -/
theorem boundary_union {X Y : Finset V} (dis : Disjoint X Y) :
    (G.boundaryEdges (X ∪ Y)).card + 2 * (G.edgesBetween X Y).card =
      (G.boundaryEdges X).card + (G.boundaryEdges Y).card := by
  have hx := G.sum_degree_shore X
  have hy := G.sum_degree_shore Y
  have hxy := G.sum_degree_shore (X ∪ Y)
  rw [sum_union dis,G.inducedEdgeCount_union dis] at hxy
  omega

theorem inducedEdgeCount_singleton (v : V) : G.inducedEdgeCount {v} = 0 := by
  unfold inducedEdgeCount
  rw [card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  have h := G.mem_inducedEdges.mp he
  rw [mem_singleton,mem_singleton] at h
  exact G.loopless e (h.1.trans h.2.symm)

theorem boundary_singleton (v : V) : (G.boundaryEdges {v}).card = G.degree v := by
  have h := G.sum_degree_shore {v}
  rw [sum_singleton,G.inducedEdgeCount_singleton] at h
  omega

/-- In a regular multigraph a tight odd set has exactly `D` crossing copies. -/
theorem boundary_of_tight_regular {D : ℕ} (reg : G.Regular D) {X : Finset V}
    (tight : G.Tight D X) : (G.boundaryEdges X).card = D := by
  have h := G.sum_degree_shore X
  rw [sum_congr rfl (fun v _ => reg v),sum_const,smul_eq_mul,tight.2] at h
  obtain ⟨s,hs⟩ := tight.1
  have expand : X.card * D = D * (X.card - 1) + D := by
    rw [hs,Nat.add_sub_cancel,Nat.add_mul,Nat.one_mul,Nat.mul_comm]
  omega

/-- In a regular multigraph without overfull sets every odd cut has at least `D` copies. -/
theorem odd_cut_of_regular_noOverfull {D : ℕ} (reg : G.Regular D) (no : G.NoOverfull D)
    {X : Finset V} (odd : Odd X.card) : D ≤ (G.boundaryEdges X).card := by
  have h := G.sum_degree_shore X
  rw [sum_congr rfl (fun v _ => reg v),sum_const,smul_eq_mul] at h
  have bound := no X odd
  obtain ⟨s,hs⟩ := odd
  have expand : X.card * D = D * (X.card - 1) + D := by
    rw [hs,Nat.add_sub_cancel,Nat.add_mul,Nat.one_mul,Nat.mul_comm]
  omega

end Overfull.V64.Multigraph
