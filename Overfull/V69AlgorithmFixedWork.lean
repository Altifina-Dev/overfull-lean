import Overfull.V69AlgorithmDensityTrace
import Overfull.V69AlgorithmRegularCosts
import Overfull.V69AlgorithmWork

/-! Composition of the fixed-density searches with the polynomial-time
minimum-cut implementation. Both fixed-density decisions use the same
local scan and arithmetic charges as the arbitrary-order decision. -/

namespace Overfull.V69.Algorithm

open Finset Overfull.V64

variable {n : ℕ}

def generalTests (P : CutPrograms) (N : ℕ) (μ : Sym2 (Fin n) → ℕ) (r : ℕ) :=
  let D := maximumDegree μ
  (totalEdges μ).size + denseTests N μ D r (P.rooted μ D)

def generalWork {P : CutPrograms} (M : CutMachine P) (N : ℕ) (μ : Sym2 (Fin n) → ℕ) (r : ℕ) :=
  scanWork n (inputLength μ r) (generalTests P N μ r) (orderCost (max N 9)) + machineSteps M (generalTrace P N μ)

def regularWork {P : CutPrograms} (M : CutMachine P) (μ : Sym2 (Fin n) → ℕ) (D r : ℕ) (v : Fin n) :=
  scanWork n (inputLength μ r) (regularTests μ D v (P.ordinary μ)) labelingBudget + machineSteps M (regularTrace P μ D v)

theorem generalTrace_le_tests (P : CutPrograms) (N : ℕ) (μ : Sym2 (Fin n) → ℕ) (r : ℕ) :
    (generalTrace P N μ).card ≤ generalTests P N μ r := by
  let m := totalEdges μ
  let D := maximumDegree μ
  have B := (oddBitLog_spec P μ m m.size 0).2.1
  simp only [generalTrace,generalTests,Multiset.card_add]
  apply Nat.add_le_add B
  split
  next h =>
    simp only [rootTrace,Multiset.card_map,separationTrace_card,denseTests,ite_eq_right (not_lt.mpr h.2)]
    change (rootEnumeration _ _).2 ≤ (rootEnumeration _ _).2+_+_
    omega
  next => exact Nat.zero_le _

theorem generalTrace_budget {E : Type} [Fintype E] {G : Multigraph (Fin n) E}
    {μ : Sym2 (Fin n) → ℕ} (weights : ∀ p, μ p = (G.bundle p).card) (P : CutPrograms) (valid : P.Valid)
    {D r N : ℕ} (deg : G.maxDegree = D) (pos : 0 < D) (cap : G.MultiplicityLE r) (high : 7 ≤ N)
    (dense : r*n < 5*D) : (generalTrace P N μ).card ≤ (totalEdges μ).size+64*n^3 := by
  have d := (maximumDegree_eq weights).trans deg
  by_cases small : n<N
  · simp only [generalTrace,show ¬N≤n from not_le.mpr small,and_false,ite_false,Multiset.add_zero]
    exact (oddBitLog_spec P μ _ _ _).2.1.trans (Nat.le_add_right ..)
  · apply (generalTrace_card P N μ).trans
    rw [d]
    apply Nat.add_le_add_left
    exact (tightList_budget weights (fun v => (G.degree_le_maxDegree v).trans_eq deg) (valid.rooted μ D) pos
      (by omega) cap dense).2

private theorem fixed_scan {n S tests B U : ℕ} (pos : 0 < S) (vertices : n ≤ S) (bound : tests ≤ B*S^10) :
    scanWork n S tests U ≤ scanCoefficient B U*S^60 := by
  have sq : S ≤ S^2 := Nat.le_self_pow (by decide) _
  have stronger : tests ≤ B*(S^2)^8 := by
    rw [←pow_mul]
    exact bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by decide)))
  have enlarge : scanWork n S tests U ≤ scanWork n (S^2) tests U := by
    unfold scanWork scanRecords scanWidth
    gcongr
  simpa only [←pow_mul] using enlarge.trans (scans_polynomial (pow_pos pos _) (vertices.trans sq) stronger (le_refl U))

def fixedCoefficient (B U C : ℕ) := scanCoefficient B U+B*C

theorem fixed_batch_bound {P : CutPrograms} (M : CutMachine P) :
    ∃ C e : ℕ, ∀ {n S tests B U : ℕ} (T : Multiset CutRequest), 0<S → n≤S → tests≤B*S^10 → T.card≤tests →
      (∀ q ∈ T, q.encode.length ≤ 5*S+6) →
      scanWork n S tests U+machineSteps M T ≤ fixedCoefficient B U C*S^(max 60 (10+e)) := by
  obtain ⟨C,e,run⟩ := machine_trace_bound M
  refine ⟨C,e,?_⟩
  intro n S tests B U T pos vertices count queries small
  have scans := fixed_scan (U := U) pos vertices count
  have timed : machineSteps M T ≤ (B*C)*S^(10+e) := calc
    _ ≤ T.card*(C*S^e) := run _ pos small
    _ ≤ (B*S^10)*(C*S^e) := Nat.mul_le_mul_right _ (queries.trans count)
    _ = _ := by rw [pow_add]; ring
  rw [fixedCoefficient,Nat.add_mul]
  exact Nat.add_le_add (scans.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_left ..))))
    (timed.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_right ..))))

theorem fixed_work_bounds {P : CutPrograms} (M : CutMachine P) (valid : P.Valid) :
    ∃ C e : ℕ, ∀ {n r : ℕ} {E : Type} [Fintype E] {G : Multigraph (Fin n) E}
      (μ : Sym2 (Fin n) → ℕ), (∀ p, μ p = (G.bundle p).card) → 0<G.maxDegree → G.MultiplicityLE r →
      let S := inputLength μ r
      let D := G.maxDegree
      (∀ N : ℕ, 7 ≤ N → r*n < 5*D → generalWork M N μ r ≤
        fixedCoefficient (1+denseCoefficient N) (orderCost (max N 9)) C*S^(max 60 (10+e))) ∧
      ∀ v : Fin n, let raw := LowCut.enumerate (P.ordinary μ) D v (List.finRange n)
        raw.2 ≤ 64*n^3 → (RegularAlgorithm.tuples (RegularAlgorithm.shores raw.1)).card ≤ (64*n^2)^5 →
        regularWork M μ D r v ≤ fixedCoefficient regularCoefficient labelingBudget C*S^(max 60 (10+e)) := by
  obtain ⟨C,e,batch⟩ := fixed_batch_bound M
  refine ⟨C,e,?_⟩
  intro n r E _ G μ weights pos cap S D
  obtain ⟨positive,nS,mS,_⟩ := input_sizes μ r
  constructor
  · intro N high dense
    have d : maximumDegree μ = D := maximumDegree_eq weights
    have count := dense_tests_bound weights d.symm (d ▸ pos) cap high (valid.rooted μ _) (d ▸ dense)
    have small : generalTests P N μ r ≤ (1+denseCoefficient N)*S^10 := by
      have le := Nat.pow_le_pow_right (n := S) positive (by decide : 8 ≤ 10)
      have s10 := Nat.le_self_pow (by decide : 10 ≠ 0) S
      have b := count.trans (Nat.mul_le_mul_left _ le)
      change (totalEdges μ).size + denseTests N μ (maximumDegree μ) r (P.rooted μ _) ≤ _
      nlinarith only [mS,b,s10]
    exact batch _ positive nS small (generalTrace_le_tests P N μ r) (generalTrace_length P N μ r)
  · intro v raw calls count
    have small := regularTests_bound μ D S v (P.ordinary μ) positive nS calls count
    have times : (regularTrace P μ D v).card ≤ regularTests μ D v (P.ordinary μ) := by
      rw [regularTrace_card]
      change raw.2 ≤ raw.2+_+_+_
      omega
    exact batch _ positive nS small times (regularTrace_length P μ D r v)

end Overfull.V69.Algorithm
