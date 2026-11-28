import Overfull.BoundaryPreparedClasses
import Overfull.FiveCrossingGraph
import Overfull.BoundaryConstants

/-! Quantitative restoration budget after extending the paired retained
subfamily by the two erroneous classes, the cut repairs and one donor. -/

namespace Overfull.BoundaryRecords

open Finset SimpleGraph
open scoped Classical

variable {V L : Type*} [Fintype V] [DecidableEq L] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

theorem crossing_after_extras (f : G.lineGraph.Coloring (Fin d)) (lab : V→L)
    (R Q : Finset (Fin d)) (extra : (Q\R).card≤33) (v : V) :
    (crossingColors f lab Q v).card≤(crossingColors f lab R v).card+33 := by
  classical
  have sub : crossingColors f lab Q v ⊆ crossingColors f lab R v ∪ (Q\R) := by
    intro c hc
    obtain ⟨cq,edge⟩ := mem_filter.mp hc
    by_cases r : c∈R
    · exact mem_union_left _ (mem_filter.mpr ⟨r,edge⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨cq,r⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left extra _))

theorem eligible_space (f : G.lineGraph.Coloring (Fin d)) (lab : V→L) (R Q : Finset (Fin d)) {s : ℕ} {α : ℝ}
    (retained : d≤R.card*(4*800^500000)) (pairing : R.card≤3*s) (inQ : s≤Q.card)
    (extra : (Q\R).card≤33)
    (bound : ∀ v,((crossingColors f lab R v).card:ℝ)≤max ((R.card:ℝ)/100) (10001*α*d)+500000)
    (num : ∀ r q b : ℕ,d≤r*(4*800^500000) → r≤3*q →
      (b:ℝ)≤max ((r:ℝ)/100) (10001*α*d)+500000+41*α*d+1000 → 2*b<q ∧ 20*b+31<q) :
    let M := max ((R.card:ℝ)/100) (10001*α*d)+500000+33
    (∀ v,((crossingColors f lab Q v).card:ℝ)≤M) ∧
      ∀ b : ℕ,(b:ℝ)≤M+41*α*d → 2*b<Q.card := by
  intro M
  constructor
  · intro v
    have h : ((crossingColors f lab Q v).card:ℝ)≤(crossingColors f lab R v).card+33 := by
      exact_mod_cast crossing_after_extras f lab R Q extra v
    change ((crossingColors f lab Q v).card:ℝ)≤max ((R.card:ℝ)/100) (10001*α*d)+500000+33
    linarith only [h,bound v]
  · intro b cap
    have room := (num R.card s b retained pairing (by dsimp only [M] at cap; linarith only [cap])).1
    exact room.trans_le inQ

end Overfull.BoundaryRecords
