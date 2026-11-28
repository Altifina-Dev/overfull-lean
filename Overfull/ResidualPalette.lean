import Overfull.Boundary

/-! At each original vertex the colors still available after coloring the
boundary are exactly as numerous as the edges still to color. -/

namespace Overfull

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

open scoped Classical in
noncomputable def missingColors {d : ℕ} (C : G.lineGraph.Coloring (Fin d)) (v : V) :
    Finset (Fin d) :=
  (Finset.univ.image (incidentColor G C v))ᶜ

omit [DecidableEq V] in
theorem mem_missingColors {d : ℕ} (C : G.lineGraph.Coloring (Fin d)) (v : V) (c : Fin d) :
    c ∈ missingColors G C v ↔ c ∉ Set.range (incidentColor G C v) := by
  classical
  simp [missingColors, Set.mem_range]

omit [DecidableEq V] in
theorem card_missingColors {d : ℕ} (C : G.lineGraph.Coloring (Fin d)) (v : V) :
    (missingColors G C v).card = d - G.degree v := by
  classical
  rw [missingColors, Finset.card_compl, Finset.card_image_of_injective _
    (incidentColor_injective G C v), Finset.card_univ,
    Fintype.card_fin, G.card_incidenceSet_eq_degree]

/-- This includes vertices of arbitrarily low original degree. -/
theorem boundary_missingColors_card {d k : ℕ} (part : V → Option (Fin k)) (bound : G.maxDegree ≤ d)
    (C : (boundaryGraph G d part).lineGraph.Coloring (Fin d)) (u : V) :
    (missingColors (boundaryGraph G d part) C (.inl u)).card =
      ((G.neighborFinset u).filter (fun v => ∃ i, part u = some i ∧ part v = some i)).card := by
  classical
  let within (v : V) := ∃ i, part u = some i ∧ part v = some i
  have exterior : (exteriorGraph G part).neighborFinset u =
      (G.neighborFinset u).filter (fun v => ¬ within v) := by
    ext v
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    rfl
  have split := Finset.card_filter_add_card_filter_not (s := G.neighborFinset u) within
  rw [← exterior, SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.card_neighborFinset_eq_degree] at split
  rw [card_missingColors, attachPrivateLeaves_degree_original]
  have hu := (G.degree_le_maxDegree u).trans bound
  change _ = ((G.neighborFinset u).filter within).card
  omega

end Overfull
