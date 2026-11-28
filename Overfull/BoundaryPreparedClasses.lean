import Overfull.BoundaryCrossingBudget

/-! Pre-pairing selected family for the assigned crossing graph in §4.2. -/

namespace Overfull.BoundaryRecords

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj] {d : ℕ}

/-- Construct the assigned switch components and retained whole classes on
the original edge set. This is the input immediately before taking the
most frequent pairing of four odd labels. -/
theorem prepare_classes (part : V → Option (Fin 5)) (U : Finset V)
    (ex : ∀ v, part v=none ↔ v∈U) {α : ℝ} (ha : 0<α) (tiny : α≤1/2)
    (small : (U.card:ℝ) ≤ α*d) (full : ∀ u∈U, J.degree u=d)
    (low : ∀ u∉U, (J.degree u:ℝ) ≤ α*d) (f : J.lineGraph.Coloring (Fin d))
    (marked : Finset (Fin d)) (few : marked.card≤2) (big : 8≤d)
    (large : 8*moveLoss 500000*(800^500000)≤d) :
    let G := switchGraph U (linkWeight J d part) α
    ∃ (lab : V → G.ConnectedComponent) (R : Finset (Fin d)), Disjoint R marked ∧
      d≤R.card*(4*800^500000) ∧ (∀ v i, part v=some i → lab v=G.connectedComponentMk i) ∧
      ∀ v, ((crossingColors f lab R v).card:ℝ) ≤ max (R.card/100:ℝ) (10001*α*d)+500000 := by
  classical
  intro G
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have cap : Fintype.card G.ConnectedComponent≤5 := by
    have surj : Function.Surjective G.connectedComponentMk := by
      intro c
      induction c using Quot.ind with
      | _ v => exact ⟨v,rfl⟩
    simpa using Fintype.card_le_of_surjective _ surj
  obtain ⟨base,T,tu,original,estimate⟩ := initial_assignment part U ex ha tiny (lt_of_lt_of_le (by decide : 0<8) big) small full low
  obtain ⟨heavy,light⟩ := estimate f
  obtain ⟨moves,lab,R,mt,_,dis,density,fixed,_,boundH,boundL⟩ :=
    native_selection f base T cap marked few big large heavy
  refine ⟨lab,R,dis,density,?_,?_⟩
  · intro v i vi
    have notU : v∉U := by
      intro m
      have eq : (none : Option (Fin 5))=some i := ((ex v).mpr m).symm.trans vi
      cases eq
    exact (fixed v (fun m => notU (tu (mt m)))).trans (original v i vi)
  · intro v
    by_cases inside : v∈T
    · have bound : 100*((crossingColors f lab R v).card:ℝ) ≤ R.card+100*500000 := by
        exact_mod_cast boundH v inside
      linarith only [bound,le_max_left (R.card/100:ℝ) (10001*α*d)]
    · have bound : ((crossingColors f lab R v).card:ℝ) ≤ (crossingColors f base univ v).card+500000 := by
        exact_mod_cast boundL v inside
      linarith only [bound,light v inside,le_max_right (R.card/100:ℝ) (10001*α*d)]

end Overfull.BoundaryRecords
