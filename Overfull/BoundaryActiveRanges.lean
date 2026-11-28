import Overfull.BoundaryPreparedClasses
import Overfull.BoundaryStarColors

/-! Every assigned label that is actually used contains an original or
genuine leaf tag. The retained crossings bound rules out a label containing
only exceptional vertices. -/

namespace Overfull.BoundaryRecords

open Finset SimpleGraph BoundaryStars
open scoped Classical

variable {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    {J : SimpleGraph V} [DecidableRel J.Adj] {d : ℕ}

theorem active_ranges (f : J.lineGraph.Coloring (Fin d)) (part : V→Option (Fin 5))
    (U : Finset V) (ex : ∀ v,part v=none ↔ v∈U) (lab : V→L) (group : Fin 5→L)
    (fixed : ∀ v i,part v=some i → lab v=group i) (full : ∀ v∈U,J.degree v=d)
    (R : Finset (Fin d)) (room : ∀ u∈U,(crossingColors f lab R u).card+U.card<R.card) (v : V) :
    ∃ i, (∃ w,part w=some i) ∧ lab v=group i := by
  by_contra none
  have exception (x : V) (same : lab x=lab v) : x∈U := by
    apply (ex x).mp
    cases tag : part x with
    | none => rfl
    | some i => exact (none ⟨i,⟨x,tag⟩,same.symm.trans (fixed x i tag)⟩).elim
  have vu := exception v rfl
  let internal := colorsAt f v (fun w => w∈U)
  have cover : R⊆crossingColors f lab R v ∪ internal := by
    intro c hc
    obtain ⟨w,near,paint⟩ := saturated_neighbor f (full v vu) c
    by_cases same : lab v=lab w
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,w,near,exception w same.symm,paint⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hc,w,near,same,paint⟩)
  have bound : internal.card≤U.card := by
    rw [show internal.card=((J.neighborFinset v).filter (fun w => w∈U)).card from card_colorsAt f v _]
    exact card_le_card (fun _ h => (mem_filter.mp h).2)
  exact (not_lt_of_ge ((card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left bound _)))) (room v vu)

end Overfull.BoundaryRecords
