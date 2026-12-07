import Overfull.V64BoundaryStatement
import Overfull.V64ApplicationsScaling

/-! The start and the end of the proof of Theorem 4.1. Edmonds' perfect
matching polytope theorem, which the manuscript cites, is stated as a
proposition and gives the distribution on perfect matchings. The last step
of the tight-set alternative is the computation for a vertex that meets at
least half of the edge cut of an even set. -/

namespace Overfull.V64

open Finset
open scoped Classical

/-- Edmonds' perfect matching polytope theorem: nonnegative edge weights
that sum to one at every vertex and to at least one on every odd edge cut
are a convex combination of perfect matchings. -/
def EdmondsMatchingPolytopeTheorem : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (x : E → ℝ),
    (∀ e, 0 ≤ x e) → (∀ v, ∑ e ∈ G.incidentEdges v, x e = 1) →
    (∀ S : Finset V, Odd S.card → 1 ≤ ∑ e ∈ G.boundaryEdges S, x e) →
    ∃ (ι : Type) (_ : Fintype ι) (M : ι → Finset E) (p : ι → ℝ),
      (∀ i, G.IsPerfectMatching (M i)) ∧ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∀ e, ∑ i, (if e ∈ M i then p i else 0) = x e

/-- The distribution on perfect matchings used in Section 4: in a
`Δ`-regular multigraph whose odd edge cuts have at least `Δ` edges, every
edge occurs with probability `1/Δ`. -/
theorem matching_distribution (edmonds : EdmondsMatchingPolytopeTheorem) {V E : Type}
    [Fintype V] [Fintype E] (G : Multigraph V E) {D : ℕ} (hD : 0 < D) (reg : G.Regular D)
    (cuts : ∀ S : Finset V, Odd S.card → D ≤ (G.boundaryEdges S).card) :
    ∃ (ι : Type) (_ : Fintype ι) (M : ι → Finset E) (p : ι → ℝ),
      (∀ i, G.IsPerfectMatching (M i)) ∧ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∀ e, ∑ i, (if e ∈ M i then p i else 0) = 1/(D:ℝ) := by
  have Dpos : (0:ℝ) < D := by exact_mod_cast hD
  apply edmonds V E G (fun _ => 1/(D:ℝ))
  · intro e
    exact (one_div_pos.mpr Dpos).le
  · intro v
    have degree : ((G.incidentEdges v).card : ℝ) = D := by exact_mod_cast reg v
    rw [sum_const,nsmul_eq_mul,degree]
    exact mul_one_div_cancel Dpos.ne'
  · intro S odd
    have large : (D:ℝ) ≤ (G.boundaryEdges S).card := by exact_mod_cast cuts S odd
    rw [sum_const,nsmul_eq_mul,mul_one_div,le_div_iff₀ Dpos,one_mul]
    exact large

namespace Multigraph

variable {V E : Type*} [Fintype E] (G : Multigraph V E)

/-- The copies at a vertex `w` of `T` cross `T` or join `w` to `T \ {w}`. -/
theorem degree_split_at {T : Finset V} {w : V} (hw : w ∈ T) :
    G.degree w = ((G.boundaryEdges T).filter (G.Incident w)).card +
      (G.edgesBetween (T.erase w) {w}).card := by
  have dis : Disjoint ((G.boundaryEdges T).filter (G.Incident w))
      (G.edgesBetween (T.erase w) {w}) := by
    rw [disjoint_left]
    intro e he hb
    have cross := (G.crosses_iff_ends T e).mp (mem_filter.mp (mem_filter.mp he).1).2
    rcases G.mem_edgesBetween.mp hb with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have e2 : (G.ends e).2 = w := mem_singleton.mp h2
      exact cross.2 ⟨(mem_erase.mp h1).2,by rw [e2]; exact hw⟩
    · have e1 : (G.ends e).1 = w := mem_singleton.mp h1
      exact cross.2 ⟨by rw [e1]; exact hw,(mem_erase.mp h2).2⟩
  rw [← card_union_of_disjoint dis]
  change (G.incidentEdges w).card = _
  congr 1
  ext e
  constructor
  · intro he
    have inc : G.Incident w e := G.mem_incidentEdges.mp he
    have loop := G.loopless e
    rcases inc with h | h
    · by_cases other : (G.ends e).2 ∈ T
      · exact mem_union.mpr (Or.inr (G.mem_edgesBetween.mpr (Or.inr
          ⟨mem_singleton.mpr h.symm,
            mem_erase.mpr ⟨fun eq => loop (h.symm.trans eq.symm),other⟩⟩)))
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
          (G.crosses_iff_ends T e).mpr ⟨Or.inl (by rw [← h]; exact hw),
            fun both => other both.2⟩⟩,Or.inl h⟩))
    · by_cases other : (G.ends e).1 ∈ T
      · exact mem_union.mpr (Or.inr (G.mem_edgesBetween.mpr (Or.inl
          ⟨mem_erase.mpr ⟨fun eq => loop (eq.trans h),other⟩,
            mem_singleton.mpr h.symm⟩)))
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
          (G.crosses_iff_ends T e).mpr ⟨Or.inr (by rw [← h]; exact hw),
            fun both => other both.1⟩⟩,Or.inr h⟩))
  · intro he
    apply G.mem_incidentEdges.mpr
    rcases mem_union.mp he with h | h
    · exact (mem_filter.mp h).2
    · rcases G.mem_edgesBetween.mp h with ⟨_,h2⟩ | ⟨h1,_⟩
      · exact Or.inr (mem_singleton.mp h2).symm
      · exact Or.inl (mem_singleton.mp h1).symm

/-- The computation that ends the tight-set alternative of Theorem 4.1. In a
`Δ`-regular multigraph whose odd edge cuts have at least `Δ` edges, a
vertex `w` of an even set `T` that meets at least half of the edge cut of
`T` meets exactly half of it, and `T \ {w}` is tight. -/
theorem tight_of_half_cut {D : ℕ} (reg : G.Regular D)
    (cuts : ∀ S : Finset V, Odd S.card → D ≤ (G.boundaryEdges S).card)
    {T : Finset V} (even : Even T.card) {w : V} (hw : w ∈ T)
    (half : (G.boundaryEdges T).card ≤
      2 * ((G.boundaryEdges T).filter (G.Incident w)).card) :
    2 * G.inducedEdgeCount (T.erase w) = D * (T.card - 2) ∧
    (G.boundaryEdges T).card = 2 * ((G.boundaryEdges T).filter (G.Incident w)).card ∧
    (G.boundaryEdges T).card ≤ 2 * D := by
  have dis : Disjoint (T.erase w) {w} := by
    rw [disjoint_singleton_right]
    exact notMem_erase w T
  have union : T.erase w ∪ {w} = T := by
    rw [union_comm,← insert_eq,insert_erase hw]
  have glue := G.boundary_union dis
  rw [union,G.boundary_singleton,reg w] at glue
  have split := G.degree_split_at hw
  rw [reg w] at split
  obtain ⟨s,hs⟩ := even
  have cardX : (T.erase w).card = T.card - 1 := card_erase_of_mem hw
  have pos : 0 < T.card := card_pos.mpr ⟨w,hw⟩
  have oddX : Odd (T.erase w).card := ⟨s-1,by omega⟩
  have cut := cuts (T.erase w) oddX
  have shore := G.sum_degree_shore (T.erase w)
  rw [sum_congr rfl (fun v _ => reg v),sum_const,smul_eq_mul,cardX] at shore
  have boundaryX : (G.boundaryEdges (T.erase w)).card = D := by omega
  refine ⟨?_,by omega,by omega⟩
  rw [boundaryX] at shore
  obtain ⟨m,hm⟩ : ∃ m, T.card = m + 2 := ⟨T.card - 2,by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2 : m + 2 - 2 = m := by omega
  rw [hm,e1,Nat.add_mul,Nat.one_mul] at shore
  rw [hm,e2,Nat.mul_comm D m]
  omega

/-- The second alternative of Theorem 4.1 from its combinatorial data: even
sets `T i` that partition the vertices with `T i \ U = V_i`, and in each of
them a vertex that meets at least half of its edge cut. -/
theorem fiveShore_of_half_cuts {D : ℕ} (reg : G.Regular D)
    (cuts : ∀ S : Finset V, Odd S.card → D ≤ (G.boundaryEdges S).card)
    {part : V → Option (Fin 5)} (T : Fin 5 → Finset V) (w : Fin 5 → V)
    (unique : ∀ v, ∃! i, v ∈ T i) (even : ∀ i, Even (T i).card)
    (cores : ∀ i v, (v ∈ T i ∧ part v ≠ none) ↔ part v = some i) (mem : ∀ i, w i ∈ T i)
    (half : ∀ i, (G.boundaryEdges (T i)).card ≤
      2 * ((G.boundaryEdges (T i)).filter (G.Incident (w i))).card) :
    G.FiveShoreStructure D part :=
  ⟨rfl,T,w,unique,even,cores,mem,
    fun i => (G.tight_of_half_cut reg cuts (even i) (mem i) (half i)).1,
    fun i => (G.tight_of_half_cut reg cuts (even i) (mem i) (half i)).2.1,
    fun i => (G.tight_of_half_cut reg cuts (even i) (mem i) (half i)).2.2⟩

end Multigraph

end Overfull.V64
