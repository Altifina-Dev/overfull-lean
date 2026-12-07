import Overfull.V69AlgorithmDensity

/-! The arbitrary-order parameter in Theorem 13.1(3). The branch is
computed from the input integers without constructing q. -/

namespace Overfull.V69.Algorithm

open Overfull.V64

variable {n : ℕ}

def parameterDecision (N : ℕ) (μ : Sym2 (Fin n) → ℕ) (D r : ℕ) (minimum : ℕ → Finset (Fin n))
    (minCut : Finset (RootVertex n) → Finset (RootVertex n) → ℕ) : Bool :=
  if 2*r*n ≤ 9*D then degreeDecision N μ D r minimum minCut else (BoundedOrder.color μ D).isSome

def orderCost (a : ℕ) := (2^(a*a)+1)^(a*a+1) * 2^(2^(a*a))
def parameterCost (k : ℕ) := orderCost (9*k+108)

theorem orderCost_mono : Monotone orderCost := by
  intro a b le
  have sq := Nat.mul_le_mul le le
  have exp := Nat.pow_le_pow_right (by decide : 0 < 2) sq
  apply Nat.mul_le_mul
  · exact (Nat.pow_le_pow_left (Nat.succ_le_succ exp) _).trans (Nat.pow_le_pow_right (by positivity) (Nat.succ_le_succ sq))
  · exact Nat.pow_le_pow_right (by decide) exp

theorem order_outside {D r : ℕ} (hr : 0 < r) (sparse : 9*D < 2*r*n) :
    let q := evenOrder D r hr
    let k := n-4*q
    q < 2*k+27 ∧ n < 9*k+108 := by
  intro q k
  have pred : q*r < D+3*r := evenOrder_predecessor D hr
  have lower : (9*q)*r < (2*n+27)*r := by nlinarith only [pred,sparse]
  have lt := Nat.lt_of_mul_lt_mul_right lower
  dsimp [k]
  omega

theorem bounded_branch_tests {D r : ℕ} (hr : 0 < r) (sparse : 9*D < 2*r*n) (μ : Sym2 (Fin n) → ℕ) :
    D.size*((BinaryCarries.allCarries ((BoundedOrder.pairs n).length+1) (BoundedOrder.patterns μ).length).length*
      (BinaryCarries.allDigits (BoundedOrder.patterns μ).length).length) ≤ D.size*parameterCost (n-4*evenOrder D r hr) :=
  (BoundedOrder.candidate_tests_bound μ D).trans
    (Nat.mul_le_mul_left _ (orderCost_mono (order_outside hr sparse).2.le))

theorem parameterDecision_iff {E : Type} [Fintype E] {G : Multigraph (Fin n) E}
    {μ : Sym2 (Fin n) → ℕ} (weights : ∀ p, μ p = (G.bundle p).card) {D r N : ℕ}
    (correct : DensityDecisionCorrect (1/2) N) (hr : 0 < r) (cap : G.MultiplicityLE r) (pos : 0 < D)
    {minimum : ℕ → Finset (Fin n)} (oddCut : ∀ d, G.maxDegree ≤ d → BinaryMinimumOddCut μ d (minimum d))
    {minCut : Finset (RootVertex n) → Finset (RootVertex n) → ℕ} (cut : RootMinimumCut μ D minCut) :
    parameterDecision N μ D r minimum minCut ↔ G.Colorable D := by
  by_cases dense : 2*r*n ≤ 9*D
  · have cast : (2:ℝ)*r*n ≤ 9*D := by exact_mod_cast dense
    have d : (r:ℝ)*n ≤ (5-1/2)*D := by linarith
    simpa only [parameterDecision,dense,ite_true] using degreeDecision_iff weights correct hr cap oddCut pos d cut
  · simpa only [parameterDecision,dense,ite_false] using BoundedOrder.color_isSome_iff μ G weights D

end Overfull.V69.Algorithm
