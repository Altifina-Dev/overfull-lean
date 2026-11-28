import Overfull.Boundary
import Overfull.Cuts

/-! Cuts of original vertex sets in the private-leaf completion. -/

namespace Overfull

open SimpleGraph

variable {V : Type*}

/-- Choose an order for the two ends of each actual edge. Neither the cut
size nor the cut degree depends on this order. -/
noncomputable def graphEdgeEnds (G : SimpleGraph V) (e : G.edgeSet) : V × V := e.val.out

private theorem edge_ends_spec (G : SimpleGraph V) (e : G.edgeSet) :
    s((graphEdgeEnds G e).1, (graphEdgeEnds G e).2) = e.val := e.val.out_eq

theorem graphEdgeEnds_loopless (G : SimpleGraph V) (e : G.edgeSet) :
    (graphEdgeEnds G e).1 ≠ (graphEdgeEnds G e).2 := by
  have h : G.Adj (graphEdgeEnds G e).1 (graphEdgeEnds G e).2 := by
    apply (G.mem_edgeSet).mp
    rw [edge_ends_spec]
    exact e.property
  exact h.ne

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
private theorem sum_edge_indicator (P : Sym2 V → Prop) [DecidablePred P] :
    (∑ e : G.edgeSet, if P e.val then (1 : ℤ) else 0) = ((G.edgeFinset.filter P).card : ℤ) := by
  calc
    _ = ∑ e ∈ G.edgeFinset, if P e then (1 : ℤ) else 0 :=
      (Finset.sum_subtype (p := fun e => e ∈ G.edgeSet) G.edgeFinset
        (fun _ => SimpleGraph.mem_edgeFinset) (fun e => if P e then (1 : ℤ) else 0)).symm
    _ = _ := by simp

omit [Fintype V] [DecidableRel G.Adj] in
private theorem incidence_indicator (e : G.edgeSet) (v : V) :
    ((if (graphEdgeEnds G e).1 ∈ ({v} : Finset V) then (1 : ℤ) else 0) +
      (if (graphEdgeEnds G e).2 ∈ ({v} : Finset V) then 1 else 0)) =
      if v ∈ e.val then 1 else 0 := by
  have h := graphEdgeEnds_loopless G e
  have hmem : v ∈ e.val ↔ v = (graphEdgeEnds G e).1 ∨ v = (graphEdgeEnds G e).2 := by
    rw [← edge_ends_spec G e]
    exact Sym2.mem_iff
  simp only [hmem]
  by_cases h₁ : (graphEdgeEnds G e).1 = v <;> by_cases h₂ : (graphEdgeEnds G e).2 = v <;>
    simp_all [eq_comm]

/-- The edge-end degree is the ordinary graph degree. -/
theorem graphEdgeEnds_degree (v : V) :
    Cuts.degree (graphEdgeEnds G) v = (G.degree v : ℤ) := by
  classical
  change (∑ e : G.edgeSet, ((if (graphEdgeEnds G e).1 ∈ ({v} : Finset V) then (1 : ℤ) else 0)
    + (if (graphEdgeEnds G e).2 ∈ ({v} : Finset V) then 1 else 0))) = _
  calc
    _ = ∑ e : G.edgeSet, if v ∈ e.val then (1 : ℤ) else 0 :=
      Finset.sum_congr rfl (fun e _ => incidence_indicator G e v)
    _ = _ := sum_edge_indicator G (fun e => v ∈ e)
    _ = _ := by rw [← G.incidenceFinset_eq_filter, G.card_incidenceFinset_eq_degree]

/-- Counting actual graph edges with both ends in a set agrees with its
induced edge count. -/
theorem graphEdgeEnds_internal (S : Finset V) :
    Cuts.internalEdges (graphEdgeEnds G) S = (inducedEdgeCount G S : ℤ) := by
  classical
  unfold Cuts.internalEdges
  calc
    _ = ∑ e : G.edgeSet, if e.val.toFinset ⊆ S then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      have h : e.val.toFinset ⊆ S ↔ (graphEdgeEnds G e).1 ∈ S ∧ (graphEdgeEnds G e).2 ∈ S := by
        rw [← edge_ends_spec G e, Sym2.toFinset_mk_eq, Finset.insert_subset_iff]
        simp
      simp only [h]
    _ = _ := sum_edge_indicator G (fun e => e.toFinset ⊆ S)
    _ = _ := by rw [G.card_filter_edgeFinset_toFinset_subset, inducedEdgeCount,
      Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]

/-- A cut edge has an endpoint on each side of the set. -/
def graphCutEdges (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ¬ e.toFinset ⊆ S ∧ ¬ e.toFinset ⊆ Sᶜ)

omit [DecidableRel G.Adj] in
private theorem crossing_indicator (S : Finset V) (e : G.edgeSet) :
    (if (graphEdgeEnds G e).1 ∈ S then
      (if (graphEdgeEnds G e).2 ∈ S then (0 : ℤ) else 1)
    else (if (graphEdgeEnds G e).2 ∈ S then 1 else 0)) =
    if ¬ e.val.toFinset ⊆ S ∧ ¬ e.val.toFinset ⊆ Sᶜ then 1 else 0 := by
  have he : e.val.toFinset = {(graphEdgeEnds G e).1, (graphEdgeEnds G e).2} := by
    rw [← edge_ends_spec G e, Sym2.toFinset_mk_eq]
  by_cases hx : (graphEdgeEnds G e).1 ∈ S <;> by_cases hy : (graphEdgeEnds G e).2 ∈ S <;>
    simp [he, Finset.insert_subset_iff, hx, hy]

theorem graphEdgeEnds_cutSize (S : Finset V) :
    Cuts.cutSize (graphEdgeEnds G) S = ((graphCutEdges G S).card : ℤ) := by
  calc
    _ = ∑ e : G.edgeSet, if ¬ e.val.toFinset ⊆ S ∧ ¬ e.val.toFinset ⊆ Sᶜ then (1 : ℤ) else 0 :=
      Finset.sum_congr rfl (fun e _ => crossing_indicator G S e)
    _ = _ := sum_edge_indicator G (fun e => ¬ e.toFinset ⊆ S ∧ ¬ e.toFinset ⊆ Sᶜ)

theorem graphEdgeEnds_cutDegree (S : Finset V) (v : V) :
    Cuts.cutDegree (graphEdgeEnds G) S v =
      (((graphCutEdges G S).filter (fun e => v ∈ e)).card : ℤ) := by
  unfold Cuts.cutDegree
  calc
    _ = ∑ e : G.edgeSet,
        if (¬ e.val.toFinset ⊆ S ∧ ¬ e.val.toFinset ⊆ Sᶜ) ∧ v ∈ e.val then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      exact (congrArg₂ (· * ·) (crossing_indicator G S e) (incidence_indicator G e v)).trans
        (by split_ifs <;> simp_all)
    _ = _ := by
      rw [graphCutEdges, Finset.filter_filter]
      exact sum_edge_indicator G (fun e => (¬ e.toFinset ⊆ S ∧ ¬ e.toFinset ⊆ Sᶜ) ∧ v ∈ e)

/-- Include original vertices into the completed graph while retaining the
same cardinality and induced edges. -/
def originalLift {a : V → ℕ} (S : Finset V) : Finset (LeafVertices a) :=
  S.map Function.Embedding.inl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem induced_lift_count (a : V → ℕ) (S : Finset V) :
    inducedEdgeCount (attachPrivateLeaves G a) (originalLift S) = inducedEdgeCount G S := by
  let e : G.induce (S : Set V) ≃g
      (attachPrivateLeaves G a).induce (↑(originalLift (a := a) S) : Set (LeafVertices a)) := by
    refine { toEquiv := Finset.equivMap Function.Embedding.inl S, map_rel_iff' := ?_ }
    intro u v
    rfl
  exact (Nat.card_congr e.mapEdgeSet).symm

private theorem lift_subset_form (a : V → ℕ) (T : Finset (LeafVertices a))
    (hT : T ⊆ originalLift (Finset.univ : Finset V)) :
    ∃ S : Finset V, originalLift S = T := by
  refine ⟨Finset.univ.filter (fun v : V => Sum.inl v ∈ T), ?_⟩
  ext x
  cases x with
  | inl v => simp [originalLift]
  | inr l =>
    have hn : Sum.inr l ∉ T := by
      intro h
      simpa [originalLift] using hT h
    simp [originalLift, hn]

/-- The cut identity for the actual private-leaf graph on an original set. -/
theorem completion_cut_identity (d : ℕ) (h : G.maxDegree ≤ d) (S : Finset V) :
    Cuts.cutSize (graphEdgeEnds (deficiencyCompletion G d)) (originalLift S) =
      (d : ℤ) * S.card - 2 * inducedEdgeCount G S := by
  rw [Cuts.regular_cut _ _ (d : ℤ) ?_, graphEdgeEnds_internal,
    induced_lift_count, originalLift, Finset.card_map]
  rintro w hw
  obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hw
  rw [graphEdgeEnds_degree]
  exact congrArg (fun n : ℕ => (n : ℤ)) (deficiencyCompletion_degree_original G d h v)

/-- In the absence of overfull sets, every odd original set has at least
`d` edges leaving it in the private-leaf completion. -/
theorem completion_odd_cut_ge (d : ℕ) (hd : G.maxDegree ≤ d) (h : NoOddOverfull G d)
    (S : Finset V) (hS : Odd S.card) :
    (d : ℤ) ≤ Cuts.cutSize (graphEdgeEnds (deficiencyCompletion G d)) (originalLift S) := by
  have hcount : (inducedEdgeCount G S : ℤ) ≤ (d : ℤ) * (↑(S.card / 2) : ℤ) := by
    exact_mod_cast h S hS
  have hsize : (S.card : ℤ) = 2 * (↑(S.card / 2) : ℤ) + 1 := by
    obtain ⟨t, ht⟩ := hS
    omega
  rw [completion_cut_identity G d hd, hsize]
  nlinarith

/-- The forbidden-part bound for an even set of original vertices, at any
original vertex, including vertices outside that set. -/
theorem completion_even_cut_dominates (d : ℕ) (hd : G.maxDegree ≤ d) (h : NoOddOverfull G d)
    (S : Finset V) (hS : Even S.card) (v : V) :
    2 * Cuts.cutDegree (graphEdgeEnds (deficiencyCompletion G d)) (originalLift S) (Sum.inl v) ≤
      Cuts.cutSize (graphEdgeEnds (deficiencyCompletion G d)) (originalLift S) := by
  apply Cuts.even_cut_dominates _ (graphEdgeEnds_loopless _) (originalLift Finset.univ) (d : ℤ)
  · intro w hw
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hw
    rw [graphEdgeEnds_degree]
    exact congrArg (fun n : ℕ => (n : ℤ)) (deficiencyCompletion_degree_original G d hd x)
  · intro T ht ho
    obtain ⟨A, rfl⟩ := lift_subset_form (fun w => d - G.degree w) T ht
    simp only [originalLift, Finset.card_map] at ho
    have ha : Odd A.card := Nat.odd_iff.mpr ho
    rw [graphEdgeEnds_internal, induced_lift_count, originalLift, Finset.card_map]
    exact_mod_cast h A ha
  · exact Finset.map_subset_map.mpr (Finset.subset_univ _)
  · simpa [originalLift, Nat.even_iff] using hS
  · simp [originalLift]

/-- The odd bound as a natural-number count of edges of the completion. -/
theorem completion_odd_cut_card (d : ℕ) (hd : G.maxDegree ≤ d) (h : NoOddOverfull G d)
    (S : Finset V) (hS : Odd S.card) :
    d ≤ (graphCutEdges (deficiencyCompletion G d) (originalLift S)).card := by
  have hc := completion_odd_cut_ge G d hd h S hS
  rw [graphEdgeEnds_cutSize] at hc
  exact_mod_cast hc

/-- The even bound directly compares the number of cut edges to the number
incident with the specified original vertex. -/
theorem completion_even_cut_card (d : ℕ) (hd : G.maxDegree ≤ d) (h : NoOddOverfull G d)
    (S : Finset V) (hS : Even S.card) (v : V) :
    let B := graphCutEdges (deficiencyCompletion G d) (originalLift S)
    2 * (B.filter (fun e => Sum.inl v ∈ e)).card ≤ B.card := by
  have hc := completion_even_cut_dominates G d hd h S hS v
  rw [graphEdgeEnds_cutSize, graphEdgeEnds_cutDegree] at hc
  exact_mod_cast hc

end Overfull
