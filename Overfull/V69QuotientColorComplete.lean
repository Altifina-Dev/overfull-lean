import Overfull.V69QuotientColorExtendProgram
import Overfull.V69QuotientColorPaintCounts
import Overfull.V69QuotientColorRows

/-! Correctness of the combined binary assignment and reserve pass. -/

namespace Overfull.V69.QuotientColor

open Finset Cover Intervals Extraction

variable {n s : ℕ}

theorem complete_spec (front reserve : Runs (Row n)) (μ : Pair n → ℕ) (U : Finset (Fin n)) (r : ℕ)
    (pos : Fin n → Fin s) (inj : Set.InjOn pos U) (cap : ∀ a ∈ U, ∀ b ∈ U, μ s(a,b) ≤ r)
    (fits : s*r ≤ width front) (frontOK : ∀ w ∈ front, matching w.1) (resOK : ∀ w ∈ reserve, matching w.1)
    (room : ∀ a b, 0 < lost front r pos (innerWeights μ U) s(a,b) →
      lost front r pos (innerWeights μ U) s(a,b)+budget reserve (lost front r pos (innerWeights μ U)) a+
      budget reserve (lost front r pos (innerWeights μ U)) b ≤ width reserve) :
    let ν := innerWeights μ U
    let out := complete front reserve r pos ν
    (∀ w ∈ out, 0 < w.2) ∧ width out = width front+width reserve ∧
    (∀ p, copies p out = copies p front+copies p reserve+ν p) ∧
    ∀ M k, (M,k) ∈ out → 0 < k → matching M := by
  let ν := innerWeights μ U
  let P := initial front r pos ν
  let need := needed front P ν
  let T := repair reserve need (pairs n)
  have init (p) : copies p P+lost front r pos ν p = copies p front+ν p :=
    init_copies front r pos ν (inner_le μ U cap) fits p
  have eq : need = lost front r pos ν := by
    funext p
    have := init p
    change copies p front+ν p-copies p P = _
    omega
  have ok := repair_size reserve need (pairs n)
  have count (p) : copies p T = copies p reserve+need p := by
    have h := repair_copies reserve need (eq ▸ room) (pairs n) (List.nodup_dedup _) p
    simpa [pairs,BoundedOrder.mem_pairs,T] using h
  have w : width P = width front := (initial_size ..).1
  have validP : ∀ M k, (M,k) ∈ P → 0 < k → matching M := by
    apply rows_of_index
    intro i hi
    rw [w] at hi
    exact init_match front μ U r pos inj cap fits hi (matches_at front frontOK hi)
  change (∀ z ∈ positiveRows (P++T), 0 < z.2) ∧ _ ∧ _ ∧ _
  refine ⟨fun _ h => of_decide_eq_true (List.mem_filter.mp h).2,?_,?_,?_⟩
  · calc
      width (positiveRows (P++T)) = width (P++T) := by
        simpa only [mass_one] using positive_mass (P++T) (fun _ => 1)
      _ = width front+width reserve := by rw [width_append,w,ok.1]
  · intro p
    change mass _ (positiveRows (P++T)) = _
    rw [positive_mass,mass_append]
    change copies p P+copies p T = copies p front+copies p reserve+ν p
    rw [count,eq]
    have h := init p
    omega
  · intro M k hw hk
    rcases List.mem_append.mp (List.mem_filter.mp hw).1 with h|h
    · exact validP M k h hk
    · exact ok.2.2 resOK (M,k) h

end Overfull.V69.QuotientColor
