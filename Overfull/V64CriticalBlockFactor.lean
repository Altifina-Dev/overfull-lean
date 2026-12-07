import Overfull.V64CriticalDoubledMatching
import Overfull.V64CriticalFoldedMatching
import Overfull.V64CriticalMatchingSupport
import Overfull.V64InteriorColoring

/-! Any near-perfect internal color class of a critical block is contained
in a spanning two-factor. The factors consist of actual original copies. -/

namespace Overfull.V64.Multigraph

open Finset CriticalMatching
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {G : Multigraph V E}

theorem degree_le_mul_support {r : ℕ} (cap : G.MultiplicityLE r) (v : V) :
    G.degree v ≤ r*G.bundleSupport.degree v := by
  have bound (p : Sym2 V) : (G.bundle p).card ≤ r := by
    induction p using Sym2.inductionOn with
    | _ u w => simpa only [bundle_mk,multiplicity] using cap u w
  rw [G.degree_by_bundle]
  calc (∑ p ∈ G.bundleSupport.incidenceFinset v, (G.bundle p).card) ≤
          ∑ _p ∈ G.bundleSupport.incidenceFinset v, r := sum_le_sum (fun p _ => bound p)
       _ = _ := by simp [Nat.mul_comm]

theorem near_perfect_extends_to_twoFactor {r d h : ℕ} {M : Finset E}
    (matching : G.IsMatching M) {y : V} (single : G.uncoveredBy M = {y})
    (cap : G.MultiplicityLE r) (deficit : G.deficiency d = d)
    (degree : ∀ v, 2 ≤ G.bundleSupport.degree v) (size : G.order+1 = 2*h)
    (large : 6*r < d) (room : (h+2)*r ≤ d) :
    ∃ F : Finset E, M ⊆ F ∧ G.SpanningTwoFactor F := by
  obtain ⟨N,fixed,pairs⟩ := G.pairing_of_matching matching
  have miss : N.mate y = y := (fixed y).mpr (single ▸ mem_singleton_self _)
  have budget : ∑ v, (d-r*G.bundleSupport.degree v) ≤ d := by
    exact (sum_le_sum (fun v (_ : v ∈ (univ : Finset V)) =>
      Nat.sub_le_sub_left (degree_le_mul_support cap v) d)).trans deficit.le
  obtain ⟨P,perf⟩ := perfect_doubled N miss degree size large room budget
  let K := folded P perf
  obtain ⟨A,kept,degs⟩ := G.choose_simple_support K (fun _ _ h => (folded_adj P perf h).1)
  have disj : Disjoint M A := disjoint_left.mpr fun e he ha =>
    (folded_adj P perf (kept e ha)).2 (pairs e he)
  refine ⟨M ∪ A,subset_union_left,?_⟩
  intro v
  rw [G.degree_onEdges_union disj,matching.degree_eq,degs]
  change (if ∃ e ∈ M, G.Incident v e then 1 else 0) + (folded P perf).degree v = 2
  rw [folded_degree]
  have iff : (¬ ∃ e ∈ M, G.Incident v e) ↔ v = y := by
    rw [← G.mem_uncoveredBy,single,mem_singleton]
  by_cases hit : ∃ e ∈ M, G.Incident v e
  · have ne : v ≠ y := fun eq => iff.mpr eq hit
    simp [hit,ne]
  · rw [ite_eq_right hit,ite_eq_left (iff.mp hit)]

end Overfull.V64.Multigraph
