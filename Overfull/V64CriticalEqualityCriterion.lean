import Overfull.V64ApplicationsCriticalDensity
import Overfull.V64SplittingCritical

/-! At the maximum possible degree r(n−1), proper odd shores satisfy the
degree bound solely by the multiplicity constraint. A just-overfull graph
therefore becomes feasible after deleting any edge. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] (G : Overfull.V64.Multigraph V E)

theorem deletion_feasible_of_full_degree {r d : ℕ} (maximal : G.maxDegree = d)
    (cap : G.MultiplicityLE r) (saturated : d = r*(G.order-1))
    (count : 2*Fintype.card E = d*(G.order-1)+2) (e : E) :
    (G.onEdges (univ.erase e)).Feasible d := by
  constructor
  · intro v
    apply le_trans _ ((G.degree_le_maxDegree v).trans_eq maximal)
    apply card_le_card_of_injOn (fun a : (univ : Finset E).erase e => a.val)
    · intro a ha
      exact G.mem_incidentEdges.mpr ((G.onEdges (univ.erase e)).mem_incidentEdges.mp ha)
    · exact Subtype.val_injective.injOn
  · intro X _
    by_cases full : X = univ
    · subst X
      rw [inducedEdgeCount_univ,card_univ,Fintype.card_coe,card_erase_of_mem (mem_univ e),card_univ]
      change 2*(Fintype.card E-1) ≤ d*(G.order-1)
      omega
    · have less := card_lt_card (ssubset_univ_iff.mpr full)
      rw [card_univ] at less
      change X.card < G.order at less
      have size := Nat.mul_le_mul_left r (show X.card ≤ G.order-1 by omega)
      rw [← saturated] at size
      calc
        _ ≤ 2*G.inducedEdgeCount X :=
          Nat.mul_le_mul_left _ (G.inducedEdgeCount_onEdges_le (univ.erase e) X)
        _ ≤ r*X.card*(X.card-1) := G.twice_inducedEdgeCount_le cap X
        _ ≤ _ := Nat.mul_le_mul_right _ size

theorem not_colorable_of_just_overfull {d : ℕ} (odd : Odd G.order)
    (count : 2*Fintype.card E = d*(G.order-1)+2) : ¬ G.Colorable d := by
  intro color
  have cap := G.noOverfull_of_colorable color univ (by simpa only [order,card_univ] using odd)
  rw [G.inducedEdgeCount_univ,card_univ] at cap
  change 2*Fintype.card E ≤ d*(G.order-1) at cap
  omega

theorem averageDegree_of_just_overfull_saturated {r d : ℕ} (pos : 0 < G.order)
    (saturated : d = r*(G.order-1)) (count : 2*Fintype.card E = d*(G.order-1)+2) :
    G.averageDegree = (d:ℝ)-r+(r+2)/(G.order:ℝ) := by
  have nR : 0 < (G.order : ℝ) := by exact_mod_cast pos
  have cast : ((G.order-1:ℕ):ℝ) = (G.order:ℝ)-1 := by
    rw [Nat.cast_sub (show 1 ≤ G.order by omega), Nat.cast_one]
  have D : (d:ℝ) = (r:ℝ)*(G.order-1:ℝ) := by rw [← cast]; exact_mod_cast saturated
  have edges : (2:ℝ)*Fintype.card E = d*(G.order-1:ℝ)+2 := by rw [← cast]; exact_mod_cast count
  unfold averageDegree
  field_simp
  nlinarith only [edges,D]

end Overfull.V64.Multigraph
