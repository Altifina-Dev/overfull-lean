import Overfull.CriticalSelectedRows
import Overfull.CriticalMiddleNeighbors
import Overfull.CaoChenLow

namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing CriticalDischarging
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} (c : PEC G (Fin D))

/-- If x has degree at most eD, all its missing colours lead at y to
vertices of degree above (1-e)D. Thus the selected rows count every
bad colour at y. -/
theorem all_bad_selected {x y : V} (hole : Hole c y x)
    (nc : ¬G.lineGraph.Colorable D) (maxdeg : G.maxDegree ≤ D)
    {e : ℝ} (low : (G.degree x:ℝ)≤e*D) :
    (selectedRows c ((1-e)*D) x y).card=(badColours c ((1-e)*D) y).card := by
  obtain ⟨f,prop⟩ := high_neighbors hole nc maxdeg
  have dis : Disjoint (badColours c ((1-e)*D) y) (missing c x) := by
    apply Finset.disjoint_left.mpr
    intro b hb bm
    let b' : ↥(missing c x) := ⟨b,bm⟩
    obtain ⟨edge,_,hi⟩ := prop b'
    obtain fr|⟨w,hw,sm⟩ := (mem_filter.mp hb).2
    · exact fr _ edge
    · have same : w = f b' := c.col_proper hw edge
      rw [same] at sm
      have hh : (D:ℝ)+2 ≤ G.degree x+G.degree (f b') := by exact_mod_cast hi
      linarith
  simpa [Finset.disjoint_iff_inter_eq_empty.mp dis] using selected_count c ((1-e)*D) x y

/-- The bad colours other than the colour back to x split into additional
low-neighbour colours and missing colours. Pairwise disjointness gives a
single count t and bounds the missing colours in every selected row. -/
theorem disjoint_rows_count {I C : Type*} [DecidableEq C]
    (s : Finset I) (U : Finset C) (M A : I → Finset C)
    (inside : ∀ i∈s, M i ∪ A i⊆U) (own : ∀ i∈s, Disjoint (M i) (A i))
    (apart : (s : Set I).PairwiseDisjoint (fun i => M i ∪ A i)) :
    ∃ t : ℕ, t≤U.card ∧ (∑ i∈s,(A i).card)=t ∧ ∀ i∈s, (M i).card+t≤U.card := by
  classical
  let E := s.biUnion A
  have au (i) (hi : i∈s) : A i ⊆ U := subset_union_right.trans (inside i hi)
  have eu : E⊆U := biUnion_subset.mpr au
  have aa : (s : Set I).PairwiseDisjoint A := by
    intro i hi j hj dif
    exact (apart hi hj dif).mono subset_union_right subset_union_right
  refine ⟨E.card,card_le_card eu,(card_biUnion aa).symm,?_⟩
  intro i hi
  have dis : Disjoint (M i) E := by
    apply Finset.disjoint_left.mpr
    intro a ma ea
    obtain ⟨j,hj,ja⟩ := mem_biUnion.mp ea
    by_cases eq : i=j
    · subst j; exact Finset.disjoint_left.mp (own i hi) ma ja
    · exact Finset.disjoint_left.mp (apart hi hj eq) (mem_union_left _ ma) (mem_union_right _ ja)
  rw [←card_union_of_disjoint dis]
  exact card_le_card (union_subset (subset_union_left.trans (inside i hi)) eu)

end Overfull.CaoChen
