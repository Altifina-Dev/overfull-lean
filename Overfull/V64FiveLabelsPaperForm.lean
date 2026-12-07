import Overfull.V64FiveLabelsHalfParts
import Overfull.V64FiveLabelsHypotheses
import Overfull.V64FiveLabelsExceptionalCorrespondence

/-! Lemma 4.3 with the hypothesis "Eulerian" in the paper's wording (every
degree is even), and the half-degree parts of `five_label_half_parts` in the
language of edge-cut slack: a part with half the degree of its label is a
part for which the singleton edge cut at the label is tight (lines 1772–1773
and 2526–2528 of the TeX). -/

namespace Overfull.V64

open Finset ContractCircuit FiveLabels
open scoped Classical

/-- **Lemma 4.3** (lines 1729–1746) with "Eulerian" as in line 1634: every
degree is even. -/
theorem five_labels_eulerian {V P E : Type} (A : System V P E) (es : Multiset E)
    (T : Finset V) (small : T.card ≤ 5)
    (supported : ∀ e ∈ es, (A.left e).1 ∈ T ∧ (A.right e).1 ∈ T)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1)
    (eulerian : Eulerian A es) (adm : Admissible A es) :
    (∃ (cs : List (Circuit A)) (R : Multiset E),
      (cs.map Circuit.edges).sum + R = es ∧ (R = 0 ∨ IsExceptional A R T)) ∧
    (¬HasDecomposition A es ↔ ∃ col : V → V → Bool, Conditions A es T col) ∧
    (¬HasDecomposition A es → ∃ col : V → V → Bool, Conditions A es T col ∧
      ∃ (cs : List (Circuit A)) (R : Multiset E), (cs.map Circuit.edges).sum + R = es ∧
        (∀ c ∈ cs, c.edges.card = 4 ∧ Alternating A col c.edges) ∧ IsExceptional A R T) :=
  five_labels A es T small supported loopless
    ((evenCuts_iff_eulerian A es T supported).mpr eulerian) adm

namespace FiveLabels

variable {V P E : Type*}

/-- The slack of the singleton edge cut at `v` for the part `(v,p)` is the
degree of `v` minus twice the size of the part. -/
theorem singleton_slack_eq (A : System V P E) (es : Multiset E)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1) (v : V) (p : P) :
    slack A es (atLabel v) (portMark A (v,p)) =
      (labelDegree A es v : ℤ) - 2 * (partSize A es (v,p) : ℤ) := by
  unfold labelDegree partSize
  induction es using Multiset.induction_on with
  | empty => simp [slack, incidences_zero]
  | cons e es ih =>
    have ne := loopless e (Multiset.mem_cons_self _ _)
    have rest := ih (fun x hx => loopless x (Multiset.mem_cons_of_mem hx))
    have step : slack A (e ::ₘ es) (atLabel v) (portMark A (v,p)) =
        score (atLabel v (A.left e).1) (atLabel v (A.right e).1) (portMark A (v,p) e) +
          slack A es (atLabel v) (portMark A (v,p)) := by
      simp [slack]
    rw [step, incidences_cons, incidences_cons, rest]
    push_cast
    by_cases hl : (A.left e).1 = v
    · have hr : ¬(A.right e).1 = v := fun h => ne (hl.trans h.symm)
      have pr : ¬A.right e = (v,p) := fun h => hr (congrArg Prod.fst h)
      by_cases pl : A.left e = (v,p) <;>
        simp [score, atLabel, portMark, hl, hr, pl, pr] <;> omega
    · have pl : ¬A.left e = (v,p) := fun h => hl (congrArg Prod.fst h)
      by_cases hr : (A.right e).1 = v
      · by_cases pr : A.right e = (v,p) <;>
          simp [score, atLabel, portMark, hl, hr, pl, pr] <;> omega
      · have pr : ¬A.right e = (v,p) := fun h => hr (congrArg Prod.fst h)
        simp [score, atLabel, hl, hr, pl, pr]

/-- A part has half the degree of its label if and only if the singleton
edge cut at the label is tight for it. -/
theorem half_part_iff_tight (A : System V P E) (es : Multiset E)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1) (v : V) (p : P) :
    2 * partSize A es (v,p) = labelDegree A es v ↔
      slack A es (atLabel v) (portMark A (v,p)) = 0 := by
  rw [singleton_slack_eq A es loopless v p]
  constructor <;> intro h <;> omega

end FiveLabels

end Overfull.V64
