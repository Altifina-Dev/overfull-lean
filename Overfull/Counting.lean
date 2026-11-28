import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-! A colour class of edges occupies two distinct vertices for each of its
edges. Counting the classes in an induced subgraph gives the overfull
obstruction for every finite simple graph. -/

namespace Overfull

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- Number of edges of the subgraph induced by the finite vertex set `X`. -/
noncomputable def inducedEdgeCount (G : SimpleGraph V) (X : Finset V) : ℕ :=
  Nat.card (G.induce (X : Set V)).edgeSet

private theorem edgeCount_le_of_coloring [Fintype V]
    (C : G.lineGraph.Coloring (Fin k)) :
    Nat.card G.edgeSet ≤ k * (Fintype.card V / 2) := by
  classical
  let : Fintype G.edgeSet := Fintype.ofFinite _
  let classes (i : Fin k) : Finset G.edgeSet := Finset.univ.filter fun e => C e = i
  let ends (e : G.edgeSet) : Finset V := e.val.toFinset
  have hclass (i : Fin k) : (classes i).card ≤ Fintype.card V / 2 := by
    have disj : ((classes i : Finset G.edgeSet) : Set G.edgeSet).PairwiseDisjoint ends := by
      intro a ha b hb hab
      apply Finset.disjoint_left.mpr
      intro v hva hvb
      have ha' : C a = i := (Finset.mem_filter.mp ha).2
      have hb' : C b = i := (Finset.mem_filter.mp hb).2
      exact C.valid (SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨hab, v, Sym2.mem_toFinset.mp hva, Sym2.mem_toFinset.mp hvb⟩) (ha'.trans hb'.symm)
    have hsum : ((classes i).biUnion ends).card = (classes i).card * 2 := by
      rw [Finset.card_biUnion disj]
      calc
        ∑ e ∈ classes i, (ends e).card = ∑ _ ∈ classes i, 2 :=
          Finset.sum_congr rfl fun e _ =>
            Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e.property)
        _ = (classes i).card * 2 := by simp
    have hbound := Finset.card_le_univ ((classes i).biUnion ends)
    omega
  calc
    Nat.card G.edgeSet = (Finset.univ : Finset G.edgeSet).card := by
      rw [Nat.card_eq_fintype_card, Finset.card_univ]
    _ = ∑ i, (classes i).card := Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
    _ ≤ ∑ _ : Fin k, Fintype.card V / 2 := Finset.sum_le_sum fun i _ => hclass i
    _ = k * (Fintype.card V / 2) := by simp

/-- Every induced subgraph of a properly `k`-edge-colourable graph satisfies
the matching bound. The colouring is a vertex colouring of the line graph. -/
theorem inducedEdgeCount_le_of_colorable (hc : G.lineGraph.Colorable k) (X : Finset V) :
    inducedEdgeCount G X ≤ k * (X.card / 2) := by
  classical
  obtain ⟨C⟩ := hc
  let inclusion := (SimpleGraph.Copy.induce G (X : Set V)).toLineGraphEmbedding
  simpa [inducedEdgeCount] using edgeCount_le_of_coloring (C.comap inclusion.toHom)

/-- On an odd vertex set the matching bound is the doubled inequality in
the overfull criterion. -/
theorem odd_inducedEdgeCount_le_of_colorable (hc : G.lineGraph.Colorable k)
    (X : Finset V) (ho : Odd X.card) :
    2 * inducedEdgeCount G X ≤ k * (X.card - 1) := by
  have hhalf : 2 * (X.card / 2) = X.card - 1 := by
    obtain ⟨n, hn⟩ := ho
    omega
  calc
    2 * inducedEdgeCount G X ≤ 2 * (k * (X.card / 2)) :=
      Nat.mul_le_mul_left _ (inducedEdgeCount_le_of_colorable hc X)
    _ = k * (2 * (X.card / 2)) := by ac_rfl
    _ = k * (X.card - 1) := by rw [hhalf]

end Overfull
