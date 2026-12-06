import Overfull.V64CorrectiveWalks

/-! Simultaneous edge-disjoint corrective walks for all paired requests.
The pool may impose any additional requirements on the signs or vertices. -/

namespace Overfull.V64.Marking

open Finset
open scoped Classical

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def endpointCount (u v : I → V) (s : Finset I) (x : V) : ℕ :=
  ∑ i ∈ s, if x = u i ∨ x = v i then 1 else 0

theorem route_requests (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : I → V) (k : I → ℕ) (pool : ∀ i, Finset (G.Walk (u i) (v i)))
    (lengths : ∀ i, pool i ⊆ G.finsetWalkLength (k i+2) (u i) (v i))
    (m L h τ : ℕ) (deg : ∀ x, G.degree x ≤ m) (maxlen : ∀ i, k i+2 ≤ L)
    (τpos : 0 < τ) (requests : ∀ x, endpointCount u v univ x ≤ h)
    (many : ∀ i, (k i+2)*((τ+h)*L)*m^(k i) +
      (k i+1)*((Fintype.card I*(L+1))/τ)*m^(k i) < (pool i).card) :
    ∃ paths : ∀ i, G.Walk (u i) (v i),
      (∀ i, paths i ∈ pool i) ∧
      (∀ i j, i ≠ j → Disjoint (paths i).edges.toFinset (paths j).edges.toFinset) ∧
      (∀ x, (SimpleGraph.fromEdgeSet (usedEdges G univ paths : Set (Sym2 V))).degree x
        ≤ (τ+h)*L) := by
  have mx (s : Finset I) (x : V) : endpointCount u v s x ≤ h := by
    apply le_trans _ (requests x)
    exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have all (s : Finset I) : ∃ paths : ∀ i, G.Walk (u i) (v i),
      (∀ i ∈ s, paths i ∈ pool i) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (paths i).edges.toFinset (paths j).edges.toFinset) ∧
      ∀ x, visitCount G s paths x ≤ τ + endpointCount u v s x := by
    induction s using Finset.induction_on with
    | empty =>
      have nonempty (i : I) := card_pos.mp ((Nat.zero_le _).trans_lt (many i))
      exact ⟨fun i => (nonempty i).choose, by simp, by simp, by simp [visitCount]⟩
    | @insert i s hi ih =>
      obtain ⟨p, good, disj, visits⟩ := ih
      let D := SimpleGraph.fromEdgeSet (usedEdges G s p : Set (Sym2 V))
      let Z := univ.filter (fun x => τ ≤ visitCount G s p x)
      have len (j : I) (hj : j ∈ s) : (p j).length ≤ L :=
        (SimpleGraph.mem_finsetWalkLength_iff.mp (lengths j (good j hj))).le.trans (maxlen j)
      have dh (x : V) : D.degree x ≤ (τ+h)*L := (degree_usedEdges G s p L len x).trans
        (Nat.mul_le_mul_right _ ((visits x).trans (Nat.add_le_add_left (mx s x) τ)))
      have small : Z.card ≤ Fintype.card I*(L+1)/τ := (saturated_card G s p L τ τpos len).trans
        (Nat.div_le_div_right (Nat.mul_le_mul_right _ s.card_le_univ))
      have available : (k i+2)*((τ+h)*L)*m^(k i) + (k i+1)*Z.card*m^(k i) < (pool i).card := by
        apply lt_of_le_of_lt _ (many i)
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small)) _
      obtain ⟨w, hw, clean, avoids⟩ := fresh_corrective_walk G m deg (k i) (u i) (v i)
        (pool i) (lengths i) D ((τ+h)*L) dh Z available
      let p' : ∀ i, G.Walk (u i) (v i) := Function.update p i w
      have self : p' i = w := Function.update_self ..
      have old (j : I) (hj : j ∈ s) : p' j = p j :=
        Function.update_of_ne (show j ≠ i by intro eq; subst j; exact hi hj) _ _
      have apart (j : I) (hj : j ∈ s) : Disjoint w.edges.toFinset (p j).edges.toFinset := by
        apply Finset.disjoint_left.mpr
        intro e ew ep
        apply clean e (List.mem_toFinset.mp ew)
        rw [show D.edgeSet = _ from SimpleGraph.edgeSet_fromEdgeSet _]
        exact ⟨mem_biUnion.mpr ⟨j, hj, ep⟩,
          G.not_isDiag_of_mem_edgeSet ((p j).edges_subset_edgeSet (List.mem_toFinset.mp ep))⟩
      refine ⟨p', ?_, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact self ▸ hw
        · exact old j hj ▸ good j hj
      · intro a ha b hb ab
        rcases mem_insert.mp ha with ea | ha
        · subst a
          have bs : b ∈ s := (mem_insert.mp hb).resolve_left ab.symm
          rw [self, old b bs]
          exact apart b bs
        · rcases mem_insert.mp hb with eb | hb
          · subst b
            rw [self, old a ha]
            exact (apart a ha).symm
          · rw [old a ha, old b hb]
            exact disj a ha b hb ab
      · intro x
        have increment : visitCount G (insert i s) p' x =
            (if x ∈ w.support then 1 else 0) + visitCount G s p x := by
          have asSum (t : Finset I) (q : ∀ j, G.Walk (u j) (v j)) :
              visitCount G t q x = ∑ j ∈ t, if x ∈ (q j).support then 1 else 0 := by
            simp [visitCount]
          rw [asSum, sum_insert hi, self, asSum]
          congr 1
          exact sum_congr rfl fun j hj => by rw [old j hj]
        rw [increment, endpointCount, sum_insert hi]
        change _ ≤ τ + ((if x = u i ∨ x = v i then 1 else 0) + endpointCount u v s x)
        by_cases touched : x ∈ w.support
        · by_cases endpt : x = u i ∨ x = v i
          · simp only [ite_eq_left touched, ite_eq_left endpt]
            have bound := visits x
            omega
          · have unsat : visitCount G s p x < τ := by
              by_contra! sat
              exact endpt (avoids x touched (mem_filter.mpr ⟨mem_univ _, sat⟩))
            simp only [ite_eq_left touched, ite_eq_right endpt, zero_add]
            omega
        · simp only [ite_eq_right touched, zero_add]
          have bound := visits x
          split_ifs <;> omega
  obtain ⟨p, good, disj, visits⟩ := all univ
  refine ⟨p, fun i => good i (mem_univ _), fun i j => disj i (mem_univ _) j (mem_univ _), fun x => ?_⟩
  have len (i : I) (hi : i ∈ univ) : (p i).length ≤ L :=
    (SimpleGraph.mem_finsetWalkLength_iff.mp (lengths i (good i hi))).le.trans (maxlen i)
  exact (degree_usedEdges G univ p L len x).trans
    (Nat.mul_le_mul_right _ ((visits x).trans (Nat.add_le_add_left (requests x) τ)))

end Overfull.V64.Marking
