import Overfull.FivePeeling

/-! The first step of the converse direction of Lemma 4.3 (lines 1759–1764 of
the TeX): repeatedly remove a compatible digon or triangle while preserving
admissibility, and stop when no further removal is possible. The result is an
edge-disjoint family of short circuits and an Eulerian admissible remainder. -/

namespace Overfull.V64.FiveLabels

open ContractCircuit
open scoped Classical

variable {V P E : Type*}

/-- A compatible digon or triangle of `es` can be removed while preserving
admissibility. The stopping rule of the proof is the negation. -/
def ShortReducible (A : System V P E) (es : Finset E) : Prop :=
  ∃ (c : Circuit A) (rest : Multiset E), rest + c.edges = es.val ∧ 0 < c.edges.card ∧
    c.edges.card ≤ 3 ∧ Admissible A rest

/-- Lines 1760–1763. The removed digons and triangles form the list `shorts`;
the remainder `Q` is Eulerian and admissible, and no further compatible digon
or triangle can be removed from it. -/
theorem peel_short (A : System V P E) (es : Finset E) (even : EvenCuts A es.val)
    (adm : Admissible A es.val) :
    ∃ (shorts : List (Circuit A)) (Q : Finset E),
      (shorts.map Circuit.edges).sum + Q.val = es.val ∧ (∀ c ∈ shorts, c.edges.card ≤ 3) ∧
      EvenCuts A Q.val ∧ Admissible A Q.val ∧ ¬ShortReducible A Q := by
  classical
  induction es using Finset.strongInductionOn with
  | _ es ih =>
    by_cases active : ShortReducible A es
    · obtain ⟨c, rest, eq, pos, small, ra⟩ := active
      have nd := es.nodup
      rw [← eq] at nd
      let tail : Finset E := ⟨rest, (Multiset.nodup_add.mp nd).1⟩
      have subset : tail ⊆ es := by
        intro e he; change e ∈ es.val; rw [← eq]; exact Multiset.mem_add.mpr (Or.inl he)
      have less : tail.card < es.card := by
        have size := congrArg Multiset.card eq
        rw [Multiset.card_add] at size
        change rest.card < es.val.card
        omega
      have re : EvenCuts A rest := by
        intro s
        obtain ⟨x, hx⟩ := even s
        obtain ⟨y, hy⟩ := FourLabel.circuit_even A c s
        rw [← eq] at hx
        simp only [slack, Multiset.map_add, Multiset.sum_add] at hx hy ⊢
        exact ⟨x - y, by omega⟩
      obtain ⟨cs, Q, covered, short, qe, qa, stop⟩ := ih tail
        (Finset.ssubset_iff_subset_ne.mpr
          ⟨subset, fun sub => (Nat.ne_of_lt less) (congrArg Finset.card sub)⟩) re ra
      refine ⟨c :: cs, Q, ?_, ?_, qe, qa, stop⟩
      · simpa [tail, ← eq, add_left_comm, add_comm, add_assoc] using
          congrArg (fun b => c.edges + b) covered
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | later
        · exact small
        · exact short d later
    · exact ⟨[], es, by simp, by simp, even, adm, active⟩

end Overfull.V64.FiveLabels
