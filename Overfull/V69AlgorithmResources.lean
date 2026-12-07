import Overfull.V69AlgorithmInput
import Overfull.V69AlgorithmParameter

/-! Counts for the separation, tuple and bounded-order digit tests used in
the general algorithm. The fixed-parameter bound has the same exponent
on input length on both sides of the density cutoff. -/

namespace Overfull.V69.Algorithm

open Finset Overfull.V64

variable {n : ℕ}

def digitTests (μ : Sym2 (Fin n) → ℕ) (D : ℕ) :=
  D.size*((BinaryCarries.allCarries ((BoundedOrder.pairs n).length+1) (BoundedOrder.patterns μ).length).length*
    (BinaryCarries.allDigits (BoundedOrder.patterns μ).length).length)

def nineTests (μ : Sym2 (Fin n) → ℕ) (D : ℕ) (X : Fin 4 → Finset (Fin n)) (W : Finset (Fin n)) :=
  if W.card = 5 ∧ W ⊆ outside X then digitTests (blockTable μ (numberedBlocks X W)) D else 0

def scanTests (μ : Sym2 (Fin n) → ℕ) (D r : ℕ) (X : Fin 4 → Finset (Fin n)) :=
  let B := univ.biUnion X
  let C := firstFour (heavy μ r B)
  if (heavy μ r B).card < 4 then 0 else ∑ v ∈ (B∪C)ᶜ, nineTests μ D X (insert v C)

def denseTests (N : ℕ) (μ : Sym2 (Fin n) → ℕ) (D r : ℕ)
    (minCut : Finset (RootVertex n) → Finset (RootVertex n) → ℕ) :=
  if n < N then digitTests μ D else
    let pool := tightList μ D minCut
    (rootEnumeration minCut D).2 + (Fintype.piFinset (fun _ : Fin 4 => pool)).card +
      match chooseFour pool with
      | none => 0
      | some X => scanTests μ D r X

def parameterTests (N : ℕ) (μ : Sym2 (Fin n) → ℕ) (D r : ℕ)
    (minCut : Finset (RootVertex n) → Finset (RootVertex n) → ℕ) :=
  if 2*r*n ≤ 9*D then 1+denseTests N μ D r minCut else digitTests μ D

def denseCoefficient (N : ℕ) := 64+64^4+orderCost (max N 9)

theorem scan_bound (μ : Sym2 (Fin n) → ℕ) (D r : ℕ) (X : Fin 4 → Finset (Fin n)) :
    scanTests μ D r X ≤ n*(D.size*orderCost 9) := by
  let B := univ.biUnion X
  let C := firstFour (heavy μ r B)
  have each (W : Finset (Fin n)) : nineTests μ D X W ≤ D.size*orderCost 9 := by
    unfold nineTests
    split
    next good =>
      have bound := BoundedOrder.candidate_tests_bound (blockTable μ (numberedBlocks X W)) D
      change digitTests _ _ ≤ D.size*orderCost (4+W.card) at bound
      have size : 4+W.card = 9 := by omega
      exact bound.trans_eq (congrArg (fun s => D.size*orderCost s) size)
    next => exact Nat.zero_le _
  simp only [scanTests]
  split
  next => exact Nat.zero_le _
  next =>
    calc (∑ v ∈ (B∪C)ᶜ,nineTests μ D X (insert v C)) ≤ ∑ _v ∈ (B∪C)ᶜ,D.size*orderCost 9 :=
           sum_le_sum fun v _ => each _
         _ ≤ n*(D.size*orderCost 9) := by
           rw [sum_const,nsmul_eq_mul,Nat.cast_id]
           exact Nat.mul_le_mul_right _ (ninthCandidates_budget μ r X)

variable {E : Type} [Fintype E] {G : Multigraph (Fin n) E} {μ : Sym2 (Fin n) → ℕ}
    (weights : ∀ p, μ p = (G.bundle p).card) {D r N : ℕ}
    (deg : G.maxDegree = D) (pos : 0 < D) (cap : G.MultiplicityLE r) (threshold : 7 ≤ N)
    {minCut : Finset (RootVertex n) → Finset (RootVertex n) → ℕ} (cut : RootMinimumCut μ D minCut)

include weights deg pos cap threshold cut
theorem dense_tests_bound (dense : r*n < 5*D) :
    denseTests N μ D r minCut ≤ denseCoefficient N*(inputLength μ r)^8 := by
  let S := inputLength μ r
  let K := orderCost (max N 9)
  obtain ⟨positive,nS,_,dS⟩ := input_sizes μ r
  rw [maximumDegree_eq weights,deg] at dS
  have powBound {j : ℕ} (h : j ≤ 8) : S^j ≤ S^8 := Nat.pow_le_pow_right positive h
  have s8 : S ≤ S^8 := by simpa only [pow_one] using powBound (j := 1) (by decide)
  by_cases small : n < N
  · rw [denseTests,ite_eq_left small]
    calc digitTests μ D ≤ D.size*orderCost n := BoundedOrder.candidate_tests_bound μ D
         _ ≤ S^8*K := Nat.mul_le_mul (dS.trans s8) (orderCost_mono (small.le.trans (le_max_left ..)))
         _ ≤ denseCoefficient N*S^8 := by unfold denseCoefficient; dsimp [K]; nlinarith
  · have listBounds := tightList_budget weights (fun v => (G.degree_le_maxDegree v).trans_eq deg)
        cut pos (by omega) cap dense
    have q := listBounds.2.trans (Nat.mul_le_mul_left 64 ((Nat.pow_le_pow_left nS 3).trans (powBound (by decide))))
    have t := (fourTuples_budget listBounds.1).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nS 8))
    let pool := tightList μ D minCut
    have scan (X : Fin 4 → Finset (Fin n)) : scanTests μ D r X ≤ K*S^8 := by
      calc _ ≤ n*(D.size*orderCost 9) := scan_bound ..
           _ ≤ S*(S*K) := Nat.mul_le_mul nS (Nat.mul_le_mul dS (orderCost_mono (le_max_right ..)))
           _ = K*S^2 := by ring
           _ ≤ _ := Nat.mul_le_mul_left K (powBound (by decide))
    simp only [denseTests,ite_eq_right small]
    cases chooseFour pool with
    | none =>
      change (rootEnumeration minCut D).2 + (Fintype.piFinset (fun _ : Fin 4 => pool)).card+0 ≤ (64+64^4+K)*S^8
      nlinarith only [q,t,Nat.zero_le (K*S^8)]
    | some X =>
      change (rootEnumeration minCut D).2 + (Fintype.piFinset (fun _ : Fin 4 => pool)).card+scanTests μ D r X ≤ (64+64^4+K)*S^8
      nlinarith only [q,t,scan X]

def parameterCoefficient (N k : ℕ) := 1+denseCoefficient N+parameterCost k

theorem parameter_tests_bound (hr : 0 < r) :
    parameterTests N μ D r minCut ≤ parameterCoefficient N (n-4*evenOrder D r hr)*(inputLength μ r)^8 := by
  let S := inputLength μ r
  let k := n-4*evenOrder D r hr
  obtain ⟨positive,_,_,dS⟩ := input_sizes μ r
  rw [maximumDegree_eq weights,deg] at dS
  have sp : 0 < S^8 := pow_pos positive _
  have s8 : S ≤ S^8 := by simpa only [pow_one] using (Nat.pow_le_pow_right positive (by decide : 1 ≤ 8))
  by_cases dense : 2*r*n ≤ 9*D
  · rw [parameterTests,ite_eq_left dense]
    have strict : r*n < 5*D := by nlinarith only [dense,pos]
    have bound := dense_tests_bound weights deg pos cap threshold cut strict
    change 1+denseTests N μ D r minCut ≤ (1+denseCoefficient N+parameterCost k)*S^8
    nlinarith only [bound,sp,Nat.zero_le (parameterCost k*S^8)]
  · rw [parameterTests,ite_eq_right dense]
    calc digitTests μ D ≤ D.size*parameterCost k := bounded_branch_tests hr (lt_of_not_ge dense) μ
         _ ≤ S^8*parameterCost k := Nat.mul_le_mul_right _ (dS.trans s8)
         _ ≤ _ := by change _ ≤ (1+denseCoefficient N+parameterCost k)*S^8; nlinarith

end Overfull.V69.Algorithm
