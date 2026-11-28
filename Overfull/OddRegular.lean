import Overfull.BoundaryCuts
import Overfull.Bipartite

/-! The odd-order branch of Theorem 1.3. A positive-degree regular graph
of odd order is itself overfull. -/

namespace Overfull

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem odd_regular_overfull_univ {d : ℕ} (reg : G.IsRegularOfDegree d)
    (positive : 0 < d) (odd : Odd (Fintype.card V)) :
    d * (Fintype.card V / 2) < inducedEdgeCount G Finset.univ := by
  classical
  have mod : (Finset.univ : Finset V).card % 2 = 1 := by
    obtain ⟨k, h⟩ := odd
    rw [Finset.card_univ]
    omega
  have h := Cuts.odd_overfull_iff (graphEdgeEnds G) Finset.univ (d : ℤ) mod (by
    intro v _
    rw [graphEdgeEnds_degree, reg v])
  rw [graphEdgeEnds_internal, graphEdgeEnds_cutSize, Finset.card_univ] at h
  have emptyCut : graphCutEdges G Finset.univ = ∅ := by simp [graphCutEdges]
  rw [emptyCut, Finset.card_empty, Nat.cast_zero] at h
  exact_mod_cast h.mpr (by exact_mod_cast positive)

theorem regular_characterization_odd {d : ℕ} (reg : G.IsRegularOfDegree d)
    (odd : Odd (Fintype.card V)) : OneFactorization G d ↔ NoOddOverfull G d := by
  refine ⟨noOddOverfull_of_oneFactorization G, fun bound => ?_⟩
  by_cases positive : 0 < d
  · have big := odd_regular_overfull_univ G reg positive odd
    have small := bound Finset.univ (by simpa only [Finset.card_univ] using odd)
    rw [Finset.card_univ] at small
    exact (big.not_ge small).elim
  · have zero : d = 0 := by omega
    have edgeless : G = ⊥ := SimpleGraph.maxDegree_eq_zero_iff.mp
      (Nat.eq_zero_of_le_zero (G.maxDegree_le_of_forall_degree_le 0 fun v => by rw [reg v, zero]))
    apply (regular_characterization_bipartite G ?_ reg).mpr bound
    rw [edgeless]
    exact ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) (by simp)⟩

end Overfull
