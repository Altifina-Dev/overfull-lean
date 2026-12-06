import Overfull.V64Obstructions

/-! Endpoint consequences of the tight-set description in Theorem 1.4.
These are counting arguments on the original vertices and edge copies. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {G : Multigraph V E}

omit [Fintype V] in
theorem size_of_tight_family {D r k : ℕ} (hr : 0 < r) (cap : G.MultiplicityLE r)
    {X : Fin k → Finset V} (family : G.TightFamily D X) (i : Fin k) :
    evenOrder D r hr - 1 ≤ (X i).card := by
  obtain ⟨size, odd, tight⟩ := family.1 i
  exact tight_card_lower hr (by omega) odd tight.symm (G.twice_inducedEdgeCount_le cap (X i))

omit [Fintype V] in
private theorem sum_and_five {D k : ℕ} {X : Fin k → Finset V}
    (family : G.TightFamily D X) {U : Finset V}
    (subset : univ.biUnion X ⊆ U) (five : (U \ univ.biUnion X).card = 5) :
    (∑ i, (X i).card) + 5 = U.card := by
  have partition := card_sdiff_add_card (t := univ.biUnion X) (s := U)
  rw [five, union_eq_left.mpr subset,
    card_biUnion (fun i _ j _ hij => family.2 i j hij)] at partition
  omega

private theorem all_equal_at_lower_sum {k b : ℕ} {f : Fin k → ℕ}
    (lower : ∀ i, b ≤ f i) (total : ∑ i, f i = k*b) (i : Fin k) : f i = b := by
  have h : (∑ _ : Fin k, b) = ∑ j, f j := by simpa using total.symm
  exact ((sum_eq_sum_iff_of_le (fun j (_ : j ∈ (univ : Finset (Fin k))) => lower j)).mp h i
    (mem_univ i)).symm

/-- At the regular endpoint all five tight sets have the smallest possible size. -/
theorem regular_endpoint_sizes {D r : ℕ} (hr : 0 < r) (cap : G.MultiplicityLE r)
    {X : Fin 5 → Finset V} (family : G.TightFamily D X)
    (five : ((univ : Finset V) \ univ.biUnion X).card = 5)
    (endpoint : G.order = 5 * evenOrder D r hr) (i : Fin 5) :
    (X i).card = evenOrder D r hr - 1 := by
  have count := sum_and_five family (subset_univ _) five
  rw [card_univ] at count
  change Fintype.card V = _ at endpoint
  exact all_equal_at_lower_sum (size_of_tight_family hr cap family) (by omega) i

/-- At either general endpoint the described obstruction has odd order
4q+1, and all four tight sets have order q-1. -/
theorem endpoint_sizes {D r : ℕ} (hr : 0 < r) (cap : G.MultiplicityLE r)
    {X : Fin 4 → Finset V} (family : G.TightFamily D X) {S : Finset V × Finset E}
    (described : G.DescribedObstruction D X S) (upper : G.order ≤ 4 * evenOrder D r hr + 2) :
    S.1.card = 4 * evenOrder D r hr + 1 ∧ ∀ i, (X i).card = evenOrder D r hr - 1 := by
  obtain ⟨_, ⟨⟨t, odd⟩, _⟩, subset, five, _⟩ := described
  have count := sum_and_five family subset five
  have lower := size_of_tight_family hr cap family
  have sumLower : 4 * (evenOrder D r hr - 1) ≤ ∑ i, (X i).card := by
    simpa using (sum_le_sum (s := univ) (fun i _ => lower i))
  have cardUpper := S.1.card_le_univ
  change Fintype.card V ≤ _ at upper
  have positive := evenOrder_two_le D hr
  exact ⟨by omega, all_equal_at_lower_sum lower (by omega)⟩

theorem deficiency_add_twice_edges {D : ℕ} (feasible : G.Feasible D) :
    G.deficiency D + 2 * Fintype.card E = G.order * D := by
  rw [← G.sum_degree, deficiency, ← sum_add_distrib]
  calc
    _ = ∑ _v : V, D := sum_congr rfl fun v _ => Nat.sub_add_cancel (feasible.1 v)
    _ = _ := by simp [order]

/-- At n=4q+1 the entire graph is the minimal obstruction. Its deficiency is
Δ and each individual edge deletion restores a Δ-edge-coloring. -/
theorem first_endpoint {D r : ℕ} (hr : 0 < r) (cap : G.MultiplicityLE r)
    (feasible : G.Feasible D) {X : Fin 4 → Finset V} (family : G.TightFamily D X)
    {S : Finset V × Finset E} (minimal : G.MinimalObstruction D S)
    (described : G.DescribedObstruction D X S) (order_eq : G.order = 4 * evenOrder D r hr + 1) :
    S = (univ, univ) ∧ G.deficiency D = D ∧ ∀ e, (G.onEdges (univ.erase e)).Colorable D := by
  classical
  have size := (endpoint_sizes hr cap family described (by omega)).1
  have vertices : S.1 = univ := eq_univ_of_card _ (size.trans order_eq.symm)
  have all_induced : G.inducedEdges univ = univ := by ext; simp
  have edges : S.2 = univ := by rw [described.1, vertices, all_induced]
  have full : S = (univ, univ) := Prod.ext vertices edges
  have tight := described.2.1.2
  rw [vertices, G.inducedEdgeCount_univ, card_univ] at tight
  have book := deficiency_add_twice_edges feasible
  have ord : Fintype.card V = 4 * evenOrder D r hr + 1 := order_eq
  have pred : Fintype.card V - 1 = 4 * evenOrder D r hr := by omega
  rw [pred] at tight
  rw [order_eq, Nat.add_mul, one_mul, tight, Nat.mul_comm D] at book
  refine ⟨full, by omega, ?_⟩
  intro e
  by_contra bad
  have smaller : G.NoncolorableSubgraph D (univ, univ.erase e) := by
    refine ⟨?_, bad⟩
    change univ.erase e ⊆ G.inducedEdges univ
    rw [all_induced]
    exact subset_univ _
  rw [full] at minimal
  have eq := minimal.eq_of_ge smaller (show (univ, univ.erase e) ≤ (univ, univ) from
    ⟨le_rfl, erase_subset _ _⟩)
  have copyEq : (univ : Finset E) = univ.erase e := congrArg Prod.snd eq
  exact (notMem_erase e univ) (copyEq ▸ mem_univ e)

/-- At n=4q+2, twice the deficit at the unique omitted vertex is the total
deficiency. No multiplicity estimate on the attachments is needed here. -/
theorem second_endpoint_degree {D r : ℕ} (hr : 0 < r) (cap : G.MultiplicityLE r)
    (feasible : G.Feasible D) {X : Fin 4 → Finset V} (family : G.TightFamily D X)
    {S : Finset V × Finset E} (described : G.DescribedObstruction D X S)
    (order_eq : G.order = 4 * evenOrder D r hr + 2) {u : V} (hu : u ∉ S.1) :
    G.degree u = D - G.deficiency D / 2 := by
  classical
  have size := (endpoint_sizes hr cap family described (by omega)).1
  have ord : Fintype.card V = 4 * evenOrder D r hr + 2 := order_eq
  have complement : S.1 = univ.erase u := by
    apply eq_of_subset_of_card_le
    · exact fun v hv => mem_erase.mpr ⟨fun h => hu (h ▸ hv), mem_univ _⟩
    · rw [card_erase_of_mem (mem_univ u), card_univ, size, ord]
      omega
  have inside : G.inducedEdges S.1 = univ \ G.incidentEdges u := by
    ext e
    simp [complement, Incident, eq_comm (a := u)]
  have split := card_sdiff_add_card (univ : Finset E) (G.incidentEdges u)
  rw [union_eq_left.mpr (subset_univ _), ← inside, card_univ] at split
  change G.inducedEdgeCount S.1 + G.degree u = _ at split
  have tight := described.2.1.2
  rw [size, Nat.add_sub_cancel] at tight
  have book := deficiency_add_twice_edges feasible
  rw [order_eq, Nat.add_mul, ← split, Nat.mul_add, tight, Nat.mul_comm D] at book
  omega

end Overfull.V64.Multigraph
