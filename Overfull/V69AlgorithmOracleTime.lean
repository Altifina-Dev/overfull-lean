import Overfull.V69AlgorithmOracleTrace

/-! Composition with the actual step bound of the cited cut machine.
The machine and the exponent below are uniform in the graph and k. -/

namespace Overfull.V69.Algorithm

open Finset

abbrev CutMachine (P : CutPrograms) := Turing.TM2ComputableInPolyTime CutRequest.encode id P.reply

/-- Count the machine steps of the actual input words in the trace,
including repeated invocations. -/
def machineSteps {P : CutPrograms} (M : CutMachine P) (trace : Multiset CutRequest) :=
  (trace.map fun q => (M.outputsFun q).steps).sum

theorem polynomial_word_bound (p : Polynomial ℕ) :
    ∃ C e : ℕ, ∀ {S t : ℕ}, 0 < S → t ≤ 5*S+6 → p.eval t ≤ C*S^e := by
  induction p using Polynomial.induction_on' with
  | monomial e a =>
    refine ⟨a*11^e,e,?_⟩
    intro S t pos small
    rw [Polynomial.eval_monomial,Nat.mul_assoc,← Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : t ≤ 11*S) _)
  | add p q hp hq =>
    obtain ⟨C,e,ep⟩ := hp
    obtain ⟨K,d,dp⟩ := hq
    refine ⟨C+K,max e d,?_⟩
    intro S t pos small
    rw [Polynomial.eval_add,Nat.add_mul]
    exact Nat.add_le_add ((ep pos small).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_left ..))))
      ((dp pos small).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_right ..))))

theorem machine_trace_bound {P : CutPrograms} (M : CutMachine P) :
    ∃ C e : ℕ, ∀ (T : Multiset CutRequest) {S : ℕ}, 0 < S → (∀ q ∈ T, q.encode.length ≤ 5*S+6) →
      machineSteps M T ≤ T.card*(C*S^e) := by
  obtain ⟨C,e,bound⟩ := polynomial_word_bound M.time
  refine ⟨C,e,?_⟩
  intro T S pos small
  unfold machineSteps
  simpa only [Multiset.card_map,nsmul_eq_mul,Nat.cast_id] using
    (Multiset.sum_le_card_nsmul (T.map fun q => (M.outputsFun q).steps) (C*S^e) (by
      intro w hw
      obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp hw
      exact (M.outputsFun q).steps_le_m.trans (bound pos (small q hq))))

end Overfull.V69.Algorithm
