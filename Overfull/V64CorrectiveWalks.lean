import Overfull.Walks
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-! Selecting corrective walks while excluding previously transferred
pairs and vertices that have reached their internal-use limit. -/

namespace Overfull.V64.Marking

open Finset
open scoped Classical

variable {V I : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every fixed family above the stability loss contains a walk using
no forbidden edge and meeting forbidden vertices only at its endpoints. -/
theorem fresh_corrective_walk (m : ℕ) (deg : ∀ x, G.degree x ≤ m) (k : ℕ) (u v : V)
    (pool : Finset (G.Walk u v)) (lengths : pool ⊆ G.finsetWalkLength (k+2) u v)
    (D : SimpleGraph V) [DecidableRel D.Adj] (d : ℕ) (budget : ∀ x, D.degree x ≤ d)
    (Z : Finset V) (many : (k+2)*d*m^k + (k+1)*Z.card*m^k < pool.card) :
    ∃ p ∈ pool, (∀ e ∈ p.edges, e ∉ D.edgeSet) ∧
      ∀ x ∈ p.support, x ∈ Z → x = u ∨ x = v := by
  let edges := Overfull.walksUsingEdge G D (k+2) u v
  let vertices := (G.finsetWalkLength (k+2) u v).filter (fun p =>
    ∃ i : Fin (k+1), p.getVert (i.val+1) ∈ Z)
  have small : (edges ∪ vertices).card < pool.card :=
    (card_union_le _ _).trans_lt ((Nat.add_le_add
      (Overfull.walkCount_using_deleted_edge_le G D m d deg budget k u v)
      (Overfull.walkCount_meeting_internal_set_le G m deg k u v Z)).trans_lt many)
  obtain ⟨p, hp, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  have he := (Finset.notMem_union.mp hout).1
  have hv := (Finset.notMem_union.mp hout).2
  have len := SimpleGraph.mem_finsetWalkLength_iff.mp (lengths hp)
  refine ⟨p, hp, fun e ep bad => he ?_, ?_⟩
  · simp only [edges, Overfull.walksUsingEdge, mem_filter]
    exact ⟨lengths hp, e, ep, bad⟩
  · intro x hx xZ
    obtain ⟨i, eq, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    by_cases zero : i = 0
    · subst i
      exact Or.inl (by simpa using eq.symm)
    by_cases last : i = p.length
    · rw [last, p.getVert_length] at eq
      exact Or.inr eq.symm
    apply False.elim (hv ?_)
    refine mem_filter.mpr ⟨lengths hp, ⟨⟨i-1, by omega⟩, ?_⟩⟩
    change p.getVert (i-1+1) ∈ Z
    rwa [show i-1+1 = i by omega, eq]

variable {u v : I → V}

noncomputable def usedEdges (s : Finset I) (paths : ∀ i, G.Walk (u i) (v i)) : Finset (Sym2 V) :=
  s.biUnion (fun i => (paths i).edges.toFinset)

noncomputable def visitCount (s : Finset I) (paths : ∀ i, G.Walk (u i) (v i)) (x : V) : ℕ :=
  (s.filter (fun i => x ∈ (paths i).support)).card

omit [DecidableRel G.Adj] in
/-- Degree of the graph of previously used pairs at a vertex is bounded
by the number of chosen walks visiting it times their maximum length. -/
theorem degree_usedEdges (s : Finset I) (paths : ∀ i, G.Walk (u i) (v i)) (L : ℕ)
    (lengths : ∀ i ∈ s, (paths i).length ≤ L) (x : V) :
    (SimpleGraph.fromEdgeSet (usedEdges G s paths : Set (Sym2 V))).degree x ≤
      visitCount G s paths x * L := by
  let D := SimpleGraph.fromEdgeSet (usedEdges G s paths : Set (Sym2 V))
  let T := s.filter (fun i => x ∈ (paths i).support)
  have sub : D.incidenceFinset x ⊆ T.biUnion (fun i => (paths i).edges.toFinset) := by
    intro e he
    have inc := SimpleGraph.mem_incidenceFinset.mp he
    have hes : e ∈ D.edgeSet := inc.1
    have mem : e ∈ usedEdges G s paths := by
      rw [show D.edgeSet = _ from SimpleGraph.edgeSet_fromEdgeSet _] at hes
      exact hes.1
    obtain ⟨i, hi, hpath⟩ := Finset.mem_biUnion.mp mem
    have hx := SimpleGraph.Walk.mem_support_of_mem_edges (List.mem_toFinset.mp hpath) inc.2
    exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hi, hx⟩, hpath⟩
  rw [← SimpleGraph.card_incidenceFinset_eq_degree]
  apply (card_le_card sub).trans
  apply card_biUnion_le_card_mul
  intro i hi
  exact (paths i).edges.toFinset_card_le.trans ((paths i).length_edges ▸ lengths i (mem_filter.mp hi).1)

omit [DecidableRel G.Adj] in
/-- Double counting visits bounds the number of saturated vertices. -/
theorem saturated_card (s : Finset I) (paths : ∀ i, G.Walk (u i) (v i)) (L τ : ℕ)
    (pos : 0 < τ) (lengths : ∀ i ∈ s, (paths i).length ≤ L) :
    (univ.filter (fun x => τ ≤ visitCount G s paths x)).card ≤ (s.card*(L+1))/τ := by
  let hit (x : V) (i : I) := if x ∈ (paths i).support then 1 else 0
  have row (x : V) : visitCount G s paths x = ∑ i ∈ s, hit x i := by simp [visitCount, hit]
  have col (i : I) (hi : i ∈ s) : (∑ x, hit x i) ≤ L+1 := by
    simp only [hit, sum_boole]
    have eq : univ.filter (fun x => x ∈ (paths i).support) = (paths i).support.toFinset := by
      ext
      simp
    rw [eq]
    exact (paths i).support.toFinset_card_le.trans (by rw [(paths i).length_support]; exact Nat.add_le_add_right (lengths i hi) 1)
  have total : (∑ x, visitCount G s paths x) ≤ s.card*(L+1) := by
    simp_rw [row]
    rw [sum_comm]
    simpa using sum_le_sum (s := s) col
  apply (Nat.le_div_iff_mul_le pos).mpr
  let Z := univ.filter (fun x => τ ≤ visitCount G s paths x)
  have minimum : Z.card*τ ≤ ∑ x ∈ Z, visitCount G s paths x := by
    simpa using sum_le_sum (s := Z) (fun x hx => (mem_filter.mp hx).2)
  exact minimum.trans ((sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans total)

end Overfull.V64.Marking
