import Overfull.FiveLabelDecomposition
import Overfull.RepairClasses

/-! The five-label Step 3 alternative for two marked matchings after
at most thirty whole unmarked color classes are selected. -/

namespace Overfull.RepairClasses

open Finset ContractCircuit ColorCircuits FiveActual

/-- The selected whole classes together with the two marked classes
decompose into actual compatible circuits and at most one exceptional
system, all on the input edge occurrences. -/
theorem decompose_two_five {X P E : Type} {I : Type*} [Fintype I] [Fintype X] (A : System X P E)
    (small : Fintype.card X ≤ 5) (loopless : ∀ e, (A.left e).1 ≠ (A.right e).1)
    (first second : Finset E) (groups : I → List (Circuit A))
    (one : ∀ p, ∀ a ∈ first, ∀ b ∈ first, Hits A p a → Hits A p b → a = b)
    (two : ∀ p, ∀ a ∈ second, ∀ b ∈ second, Hits A p a → Hits A p b → a = b)
    (even : EvenCuts A (first.val + second.val + ∑ i, classBag A (groups i)))
    (adm : Admissible A (first.val + second.val + ∑ i, classBag A (groups i))) :
    ∃ (keep : Finset I) (cs : List (Circuit A)) (n : ℕ) (ident : Fin n → E) (R : Finset (Fin n)),
      keep.card≤30 ∧ (cs.map Circuit.edges).sum+R.val.map ident =
        first.val+second.val+∑ i∈keep, classBag A (groups i) ∧
      (R=∅ ∨ ExceptionalOn (FourLabel.reindex A ident) univ R) := by
  classical
  obtain ⟨keep,limit,valid,parity⟩ := choose_for_two A small first second groups one two even adm
  obtain ⟨cs,n,ident,R,partition,exceptional⟩ :=
    five_label_occurrences A _ univ (by simpa using small) (fun _ _ => ⟨mem_univ _,mem_univ _⟩)
      (fun e _ => loopless e) parity valid
  exact ⟨keep,cs,n,ident,R,limit,partition,exceptional⟩

end Overfull.RepairClasses
