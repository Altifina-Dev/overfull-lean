import Overfull.FiveMatching
import Overfull.RepairClasses

/-! The selected two-color repair on a finite inventory of distinct
physical edge copies. Each residual edge keeps the same original
identifier, including auxiliary parallel copies. -/

namespace Overfull.RepairClasses

open Finset FiveActual ContractCircuit FiveCorners
open scoped Classical

variable {E P I : Type} [Fintype I]

theorem physical_two (A : System L P E) (all first second : Finset E) (groups : I→List (Circuit A))
    (partition : first.val+second.val+∑ j,classBag A (groups j)=all.val)
    (loopless : ∀ e∈all,(A.left e).1≠(A.right e).1)
    (one : Matching A first) (two : Matching A second)
    (even : EvenCuts A all.val) (adm : Admissible A all.val) :
    ∃ (keep : Finset I) (cs : List (Circuit A)) (R : Finset E),
      keep.card≤30 ∧ (cs.map Circuit.edges).sum+R.val=
        first.val+second.val+∑ j∈keep,classBag A (groups j) ∧
      (R=∅ ∨ Nonempty (Exceptional A R)) := by
  classical
  obtain ⟨keep,limit,valid,parity⟩ := choose_for_two A (by simp) first second groups one two
    (partition.symm ▸ even) (partition.symm ▸ adm)
  let chosen := first.val+second.val+∑ j∈keep,classBag A (groups j)
  let outside := ∑ j∈univ\keep,classBag A (groups j)
  have cover : chosen+outside=all.val := by
    have eq := sum_sdiff (f:=fun j=>classBag A (groups j)) (subset_univ keep)
    change _+_+(∑ j∈keep,_) + (∑ j∈univ\keep,_) = _
    rw [add_assoc,add_comm (∑ j∈keep,_),eq,partition]
  have nd := all.nodup
  rw [←cover] at nd
  let chosenSet : Finset E := ⟨chosen,(Multiset.nodup_add.mp nd).1⟩
  have here (e : E) (he : e∈chosenSet) : e∈all := show e∈all.val from cover ▸ Multiset.mem_add.mpr (Or.inl he)
  obtain ⟨cs,R,sel,ex⟩ := five_label_decomposition A chosenSet (fun e he => loopless e (here e he)) parity valid
  exact ⟨keep,cs,R,limit,sel,ex⟩

end Overfull.RepairClasses
