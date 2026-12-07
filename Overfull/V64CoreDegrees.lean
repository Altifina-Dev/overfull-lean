import Overfull.V64CorePalette
import Overfull.V64BoundaryStatement
import Overfull.V64GreedyExtension

/-! Copies inside and outside the graphs `H_V` of the cores, and the degree
counts used in the proof of Theorem 6.1. -/

namespace Overfull.V64

open Finset
open scoped Classical

namespace CoreLabels

variable {V E : Type} [Fintype V] [Fintype E] {k : ℕ} (c : CoreLabels V k) (G : Multigraph V E)

/-- The copies outside all graphs `H_V`: the boundary graph together with
the copies inside one part of a bipartite core. This is the graph `J'`. -/
noncomputable def outerCopies : Finset E := univ.filter fun e => ∀ i, e ∉ c.coreCopies G i

omit [Fintype V] in
theorem mem_outerCopies {e : E} : e ∈ c.outerCopies G ↔ ∀ i, e ∉ c.coreCopies G i := by
  simp [outerCopies]

omit [Fintype V] in
theorem boundary_subset_outer : G.boundaryCopies c.part ⊆ c.outerCopies G := by
  intro e he
  have h := (mem_filter.mp he).2
  exact (c.mem_outerCopies G).mpr fun i hi =>
    h ⟨i,((c.mem_coreCopies G).mp hi).1,((c.mem_coreCopies G).mp hi).2.1⟩

omit [Fintype V] in
/-- A copy of some `H_V` at a vertex of core `i` belongs to core `i`. -/
theorem core_of_incident {i j : Fin k} {v : V} {e : E} (hv : c.part v = some i)
    (he : e ∈ c.coreCopies G j) (inc : G.Incident v e) : j = i := by
  have link := (c.mem_coreCopies G).mp he
  rcases inc with h | h
  · rw [h] at hv
    exact Option.some.inj (link.1.symm.trans hv)
  · rw [h] at hv
    exact Option.some.inj (link.2.1.symm.trans hv)

omit [Fintype V] in
theorem coreCopies_disjoint {i j : Fin k} {e : E} (hi : e ∈ c.coreCopies G i)
    (hj : e ∈ c.coreCopies G j) : i = j :=
  c.core_of_incident G ((c.mem_coreCopies G).mp hj).1 hi (Or.inl rfl)

omit [Fintype V] in
/-- The copies at a vertex of core `i` are outer copies or copies of `H_V`. -/
theorem degree_split {i : Fin k} {v : V} (hv : c.part v = some i) :
    G.degree v = ((c.outerCopies G).filter (G.Incident v)).card +
      ((c.coreCopies G i).filter (G.Incident v)).card := by
  have split : G.incidentEdges v = (c.outerCopies G).filter (G.Incident v) ∪
      (c.coreCopies G i).filter (G.Incident v) := by
    ext e
    simp only [Multigraph.mem_incidentEdges,mem_union,mem_filter,c.mem_outerCopies G]
    constructor
    · intro inc
      by_cases out : ∀ j, e ∉ c.coreCopies G j
      · exact Or.inl ⟨out,inc⟩
      · push Not at out
        obtain ⟨j,hj⟩ := out
        have eq := c.core_of_incident G hv hj inc
        rw [eq] at hj
        exact Or.inr ⟨hj,inc⟩
    · rintro (⟨_,inc⟩ | ⟨_,inc⟩) <;> exact inc
  have dis : Disjoint ((c.outerCopies G).filter (G.Incident v))
      ((c.coreCopies G i).filter (G.Incident v)) := by
    rw [disjoint_left]
    intro e h₁ h₂
    exact (c.mem_outerCopies G).mp (mem_filter.mp h₁).1 i (mem_filter.mp h₂).1
  change (G.incidentEdges v).card = _
  rw [split,card_union_of_disjoint dis]

omit [Fintype V] in
/-- Every copy at an exceptional vertex is a boundary copy. -/
theorem incident_boundary_of_exceptional {v : V} (hv : c.part v = none) {e : E}
    (inc : G.Incident v e) : e ∈ G.boundaryCopies c.part := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rintro ⟨i,h1,h2⟩
  rcases inc with h | h
  · rw [h,h1] at hv
    cases hv
  · rw [h,h2] at hv
    cases hv

/-- The degree of a vertex in its graph `H_V` is the sum of the
multiplicities of its pairs in `H_V`. -/
theorem coreDegree_eq_sum (i : Fin k) (v : V) :
    (((c.coreCopies G i).filter (G.Incident v)).card : ℝ) =
      ∑ u ∈ univ.filter (c.Linked i v), (G.multiplicity v u : ℝ) := by
  have eq : (c.coreCopies G i).filter (G.Incident v) =
      (univ.filter (c.Linked i v)).biUnion (fun u => G.parallelEdges v u) := by
    ext e
    simp only [mem_filter,mem_biUnion,mem_univ,true_and,Multigraph.parallelEdges,
      c.mem_coreCopies G]
    constructor
    · rintro ⟨link,inc⟩
      rcases inc with h | h
      · exact ⟨(G.ends e).2,by rw [h]; exact link,Or.inl (Prod.ext h.symm rfl)⟩
      · exact ⟨(G.ends e).1,by rw [h]; exact Linked.symm c link,Or.inr (Prod.ext rfl h.symm)⟩
    · rintro ⟨u,link,j⟩
      rcases j with h | h
      · exact ⟨by rw [h]; exact link,Or.inl (congrArg Prod.fst h).symm⟩
      · exact ⟨by rw [h]; exact Linked.symm c link,Or.inr (congrArg Prod.snd h).symm⟩
  have dis : ((univ.filter (c.Linked i v) : Finset V) : Set V).PairwiseDisjoint
      (fun u => G.parallelEdges v u) := by
    intro u _ u' _ ne
    apply Finset.disjoint_left.mpr
    intro e he he'
    apply ne
    have j := (mem_filter.mp he).2
    have j' := (mem_filter.mp he').2
    rcases j with h | h <;> rcases j' with h' | h'
    · exact congrArg Prod.snd (h.symm.trans h')
    · have b : u = v := congrArg Prod.snd (h.symm.trans h')
      exact (G.loopless e (by rw [h]; exact b.symm)).elim
    · have a : u = v := congrArg Prod.fst (h.symm.trans h')
      exact (G.loopless e (by rw [h]; exact a)).elim
    · exact congrArg Prod.fst (h.symm.trans h')
  rw [eq,card_biUnion dis,Nat.cast_sum]
  rfl

end CoreLabels

end Overfull.V64
