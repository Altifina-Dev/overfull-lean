import Overfull.V64CriticalEqualityFamily
import Overfull.V64GeneralClassConverse

/-! Corollary 12.1(1,3) directly from Claim 11.2. Criticality makes the
induced four-block obstruction equal to the whole graph. -/

namespace Overfull.V64

open Finset
open scoped Classical

/-- The classification, total deficiency, and sharp average-degree conclusions
of Corollary 12.1(1,3). Equality examples are given by `critical_equality_examples`. -/
theorem critical_density (edmonds : EdmondsMatchingPolytopeTheorem) (ten : PlantholtTipnisTen)
    (c : ℝ) (cp : 0 < c) (c1 : c < 1) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (r d : ℕ),
      0 < r → n₀ ≤ G.order → G.Critical d → G.MultiplicityLE r → (r:ℝ)*G.order ≤ (5-c)*d →
      Odd G.order ∧ G.CriticalAlternative d ∧
      (r*(2*((G.order-1)/8)-1) < d → Fintype.card E = d*(G.order/2)+1 ∧ G.deficiency d = d-2) ∧
      G.averageDegree = (d:ℝ)-G.deficiency d/G.order ∧
      (d:ℝ)-r+(r+2)/G.order ≤ G.averageDegree ∧ (2*d+2)/3 < (d:ℝ)-r+(r+2)/G.order ∧
      (G.averageDegree = (d:ℝ)-r+(r+2)/G.order ↔ d = r*(G.order-1)) := by
  obtain ⟨L,core⟩ := four_old_of_edmonds edmonds ten c cp c1
  refine ⟨max 25 (5*L),by omega,?_⟩
  intro V E _ _ G r d rp large crit cap dense
  have room (n : ℕ) (bound : 5*n ≤ G.order) : n*r ≤ d := by
    have le : (5:ℝ)*n ≤ G.order := by exact_mod_cast bound
    have h : (n:ℝ)*r ≤ d := by
      nlinarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg r),
        dense,mul_nonneg cp.le (Nat.cast_nonneg d)]
    exact_mod_cast h
  have high := room 5 (by omega)
  have dp : 0 < d := by omega
  have classify (f : G.Feasible d) := core d r rp dp (room L (by omega)) V E G f cap crit.2.2.1 dense
  have pack (f : G.Feasible d) : 4*(evenOrder d r rp-1)+5 ≤ G.order := by
    have h := (classify f).2.1
    change 4*evenOrder d r rp+1 ≤ G.order at h
    have := evenOrder_two_le d rp
    omega
  have alt : G.CriticalAlternative d := by
    by_cases no : G.NoOverfull d
    · have f : G.Feasible d := ⟨fun v => (G.degree_le_maxDegree v).trans_eq crit.2.1,no⟩
      obtain ⟨X,U,fam,desc⟩ := (classify f).1
      have eq := crit.subgraph_eq_top G (desc.noncolorable fam)
      have top : G.DescribedObstruction d X (univ,univ) := eq ▸ desc
      have full := top.2.1.2
      rw [G.inducedEdgeCount_univ,card_univ] at full
      change 2*Fintype.card E = d*(G.order-1) at full
      have size : G.order-1+1 = G.order := by omega
      have sum : G.order*d = d*(G.order-1)+d := by
        calc G.order*d = ((G.order-1)+1)*d := by rw [size]
             _ = _ := by ring
      exact Or.inr ⟨f,top.2.1,by rw [G.deficiency_eq f.1,full,sum]; omega,X,fam,top⟩
    · exact Or.inl (crit.just_overfull G no)
  have parity : Odd G.order := by
    rcases alt with a | b
    · exact a.1
    · simpa only [Multigraph.order,card_univ] using b.2.1.1
  refine ⟨parity,alt,?_,G.averageDegree_eq (by omega) (fun v => (G.degree_le_maxDegree v).trans_eq crit.2.1),
    crit.averageDegree_bounds_of_count G rp cap alt pack (by omega) high⟩
  intro threshold
  rcases alt with h | h
  · exact h.2
  · exact (general_count_impossible dp rp threshold (pack h.1)).elim

end Overfull.V64
