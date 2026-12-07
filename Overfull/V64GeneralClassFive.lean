import Overfull.V64GeneralClassOverlap

/-! The two-stage bound in Section 11 first proves w+z ≤ 5/c and then
uses integrality to obtain w+z ≤ 5 as soon as 25r < c²Δ. -/

namespace Overfull.V64

open Finset
open scoped Classical

private theorem overlap_at_most_five {w z d r : ℕ} {c : ℝ} (cp : 0 < c) (hd : 0 < d)
    (large : 25*(r:ℝ) < c^2*d) (wSmall : (r:ℝ)*w ≤ (1-c)*d) (zSmall : (r:ℝ)*z ≤ (1-c)*d)
    (bound : (w+z)*d ≤ r*w*(w-1) + r*z*(z-1) + 5*d) : w+z ≤ 5 := by
  have coarse : (w+z)*d ≤ r*w*w+r*z*z+5*d := by
    refine bound.trans (Nat.add_le_add_right (Nat.add_le_add ?_ ?_) _)
    · exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
    · exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
  have read : ((w:ℝ)+z)*d ≤ (r:ℝ)*w*w+r*z*z+5*d := by exact_mod_cast coarse
  have dpos : (0:ℝ) < d := by exact_mod_cast hd
  have budget : c*((w:ℝ)+z) ≤ 5 := by
    apply ((mul_le_mul_iff_left₀ dpos).mp)
    nlinarith only [read,mul_le_mul_of_nonneg_right wSmall (Nat.cast_nonneg w),
      mul_le_mul_of_nonneg_right zSmall (Nat.cast_nonneg z)]
  have nonneg : 0 ≤ c*((w:ℝ)+z) := mul_nonneg cp.le (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have square := mul_self_le_mul_self nonneg budget
  have strict : (r:ℝ)*((w:ℝ)+z)^2 < d := by
    by_contra! h
    have opposite := mul_le_mul_of_nonneg_left h (sq_nonneg c)
    have upper := mul_le_mul_of_nonneg_left square (Nat.cast_nonneg r : (0:ℝ) ≤ r)
    nlinarith only [large,opposite,upper]
  have six : (w:ℝ)+z < 6 := by
    apply ((mul_lt_mul_iff_left₀ dpos).mp)
    nlinarith only [strict,read,mul_nonneg (mul_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r)
      (Nat.cast_nonneg w)) (Nat.cast_nonneg z)]
  have integer : w+z < 6 := by exact_mod_cast six
  omega

theorem prescribed_difference_at_most_five {V E : Type*} [Fintype V] [Fintype E] {G : Multigraph V E}
    {d r : ℕ} (hr : 0 < r) (hd : 0 < d) {c : ℝ} (cp : 0 < c)
    (large : 25*(r:ℝ) < c^2*d) (dense : (r:ℝ)*Fintype.card V ≤ (5-c)*d)
    (feasible : G.Feasible d) (cap : G.MultiplicityLE r) {U : Finset V} (tight : G.Tight d U)
    (order : 4*evenOrder d r hr + 1 ≤ U.card) {X : Fin 4 → Finset V} (family : G.TightFamily d X) :
    (U \ univ.biUnion X).card + ((univ.biUnion X) \ U).card ≤ 5 := by
  classical
  let B := univ.biUnion X
  have blockSize : ∀ i, evenOrder d r hr-1 ≤ (X i).card := Multigraph.size_of_tight_family hr cap family
  have cover : 4*(evenOrder d r hr-1) ≤ B.card := by
    rw [show B.card = ∑ i, (X i).card from card_biUnion (fun i _ j _ ne => family.2 i j ne)]
    simpa using sum_le_sum (s := (univ : Finset (Fin 4))) (fun i _ => blockSize i)
  have capacity := evenOrder_capacity d hr
  have big (a : ℕ) (size : 4*(evenOrder d r hr-1) ≤ a) : 4*d ≤ r*a := by
    calc 4*d ≤ 4*(r*(evenOrder d r hr-1)) := Nat.mul_le_mul_left 4 capacity
         _ = r*(4*(evenOrder d r hr-1)) := Nat.mul_left_comm ..
         _ ≤ r*a := Nat.mul_le_mul_left r size
  have bound (T A : Finset V) (size : 4*(evenOrder d r hr-1) ≤ A.card) :
      (r:ℝ)*(T \ A).card ≤ (1-c)*d := by
    have fit : (T \ A).card + A.card ≤ Fintype.card V := by
      rw [← card_union_of_disjoint sdiff_disjoint]
      exact card_le_univ _
    have small : r*(T \ A).card+4*d ≤ r*Fintype.card V := by
      calc _ ≤ r*(T \ A).card+r*A.card := Nat.add_le_add_left (big _ size) _
           _ = _ := (Nat.mul_add ..).symm
           _ ≤ _ := Nat.mul_le_mul_left r fit
    have read : (r:ℝ)*(T \ A).card+4*d ≤ (r:ℝ)*Fintype.card V := by exact_mod_cast small
    linarith
  exact overlap_at_most_five cp hd large (bound U B cover) (bound B U (by omega))
    (Multigraph.tight_family_overlap feasible.1 cap tight family)

end Overfull.V64
