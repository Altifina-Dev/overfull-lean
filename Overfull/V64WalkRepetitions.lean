import Overfull.Walks

/-! The precise binomial constant for vertex repetitions in the
marked-walk expectation. On removing the initial edge, the newly
permitted repetitions involve the initial vertex or the two new endpoints. -/

namespace Overfull.V64.Marking

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem repeated_count (m : ℕ) (deg : ∀ v, G.degree v ≤ m) (k : ℕ) (u v : V) :
    (Overfull.walksWithRepetition G (k+2) u v).card ≤ (k+3).choose 2 * m^k := by
  classical
  induction k generalizing u with
  | zero =>
    exact (Overfull.walkCount_with_repetition_le G m deg 0 u v).trans (by norm_num)
  | succ k ih =>
    let start := (G.finsetWalkLength (k+3) u v).filter
      (fun p => ∃ i : Fin (k+2), p.getVert (i.val+1) ∈ ({u} : Finset V))
    let rest := univ.biUnion (fun w : G.neighborSet u =>
      (Overfull.walksWithRepetition G (k+2) w.val v).image (SimpleGraph.Walk.cons w.property))
    let second : Finset (G.Walk u v) :=
      if h : G.Adj u v then (G.finsetWalkLength (k+2) v v).image (SimpleGraph.Walk.cons h) else ∅
    have covered : Overfull.walksWithRepetition G (k+3) u v ⊆ start ∪ second ∪ rest := by
      intro p hp
      obtain ⟨hl, i, j, hij, hj, inside, eq⟩ := Finset.mem_filter.mp hp
      have len := SimpleGraph.mem_finsetWalkLength_iff.mp hl
      by_cases zero : i = 0
      · subst i
        have jlt : j < k+3 := by omega
        apply Finset.mem_union_left
        apply Finset.mem_union_left
        refine Finset.mem_filter.mpr ⟨hl, ⟨⟨j-1, by omega⟩, ?_⟩⟩
        change p.getVert (j-1+1) ∈ ({u} : Finset V)
        rw [show j-1+1 = j by omega, ← eq]
        simp
      · cases p with
        | nil => simp at len
        | @cons _ w _ h q =>
          have lenq : q.length = k+2 := by simp only [SimpleGraph.Walk.length_cons] at len; omega
          have eq' : q.getVert (i-1) = q.getVert (j-1) := by
            simpa only [q.getVert_cons h zero, q.getVert_cons h (by omega : j ≠ 0)] using eq
          by_cases tailEnds : i = 1 ∧ j = k+3
          · obtain ⟨rfl, rfl⟩ := tailEnds
            have last : q.getVert (k+2) = v := q.getVert_of_length_le lenq.le
            have wv : w = v := by simpa [last] using eq'
            subst w
            apply Finset.mem_union_left
            apply Finset.mem_union_right
            simp only [second, dite_eq_left h]
            exact Finset.mem_image.mpr ⟨q, SimpleGraph.mem_finsetWalkLength_iff.mpr lenq, rfl⟩
          · apply Finset.mem_union_right
            apply Finset.mem_biUnion.mpr ⟨⟨w, h⟩, mem_univ _, ?_⟩
            apply Finset.mem_image.mpr
            refine ⟨q, ?_, rfl⟩
            apply Finset.mem_filter.mpr
            refine ⟨SimpleGraph.mem_finsetWalkLength_iff.mpr lenq, i-1, j-1, by omega,
              by omega, by omega, eq'⟩
    have hs : start.card ≤ (k+2)*m^(k+1) := by
      simpa only [card_singleton, mul_one] using
        Overfull.walkCount_meeting_internal_set_le G m deg (k+1) u v {u}
    have h2 : second.card ≤ m^(k+1) := by
      unfold second
      split
      · exact card_image_le.trans (Overfull.walkCount_le_pow G m deg (k+1) v v)
      · simp
    have hr : rest.card ≤ m * ((k+3).choose 2 * m^k) := by
      apply (card_biUnion_le_card_mul _ _ _ (fun w _ => card_image_le.trans (ih w.val))).trans
      apply Nat.mul_le_mul_right
      simpa only [card_univ, G.card_neighborSet_eq_degree] using deg u
    calc
      _ ≤ _ := card_le_card covered
      _ ≤ start.card + second.card + rest.card :=
        (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add hs h2) hr
      _ = (k+1+3).choose 2 * m^(k+1) := by
        rw [show (k+1+3).choose 2 = k+3+(k+3).choose 2 by
          simpa only [Nat.choose_one_right] using Nat.choose_succ_succ (k+3) 1, pow_succ]
        ring

end Overfull.V64.Marking
