import Overfull.V64PetersenMatchingRows

/-! The finite Petersen matching cases in Lemma 11.1. A row is blocked if
one of its edges is internal to the specified five-vertex shore. -/

namespace Overfull.V64.OutsideAttachments

open Finset PetersenWeights

def around (z : PetersenVertex) : Fin 3 → Slot :=
  if z.1 then ![![5,8,10], ![6,9,11], ![5,7,12], ![6,8,13], ![7,9,14]] z.2
  else ![![0,4,10], ![0,1,11], ![1,2,12], ![2,3,13], ![3,4,14]] z.2

def first (p : Slot) (flip : Bool) : Row := if flip then (rows p).2 else (rows p).1

def inside (S : Finset PetersenVertex) (p : Slot) : Prop :=
  (ends p).1 ∈ S ∧ (ends p).2 ∈ S

def meets (S : Finset PetersenVertex) (p : Slot) : Prop :=
  (ends p).1 ∈ S ∨ (ends p).2 ∈ S

instance (S : Finset PetersenVertex) (p : Slot) : Decidable (inside S p) :=
  inferInstanceAs (Decidable (_ ∧ _))
instance (S : Finset PetersenVertex) (p : Slot) : Decidable (meets S p) :=
  inferInstanceAs (Decidable (_ ∨ _))

def blocked (S : Finset PetersenVertex) (j : Row) : Prop := ∃ p ∈ rowSlots j, inside S p

instance (S : Finset PetersenVertex) (j : Row) : Decidable (blocked S j) := by
  unfold blocked
  infer_instance

def shared (S : Finset PetersenVertex) (j k : Row) : Prop :=
  ∃ p ∈ rowSlots j, p ∈ rowSlots k ∧ inside S p

instance (S : Finset PetersenVertex) (j k : Row) : Decidable (shared S j k) := by
  unfold shared
  infer_instance

theorem around_slots : ∀ z i, {around z i, around z (i+1), around z (i+2)} = vertexSlots z := by decide

theorem around_distinct : ∀ z (i : Fin 3), around z i ≠ around z (i+1) ∧
    around z i ≠ around z (i+2) ∧ around z (i+1) ≠ around z (i+2) := by decide

theorem around_ends : ∀ z i, (ends (around z i)).1 = z ∨ (ends (around z i)).2 = z := by decide

/-- In the two-neighbor case the two rows on the third bundle are blocked.
In the one-neighbor case two rows avoiding that neighbor meet on a common
internal edge, and the other two rows are blocked individually. -/
def CasesAt (S : Finset PetersenVertex) (z : PetersenVertex) (i : Fin 3) : Prop :=
  let a := around z i
  let b := around z (i+1)
  let c := around z (i+2)
  (meets S a ∧ meets S b ∧ blocked S (rows c).1 ∧ blocked S (rows c).2) ∨
  (meets S a ∧ ∃ x y : Bool, shared S (first b x) (first c y) ∧
    blocked S (first b (!x)) ∧ blocked S (first c (!y)))

instance (S : Finset PetersenVertex) (z : PetersenVertex) (i : Fin 3) : Decidable (CasesAt S z i) := by
  unfold CasesAt
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem matching_cases : ∀ S : Finset PetersenVertex, S.card = 5 → (∃ j : Row, ¬ blocked S j) →
    ∀ z ∉ S, ∃ i : Fin 3, CasesAt S z i := by
  decide +kernel

theorem around_rows_distinct : ∀ z (i : Fin 3) (x y : Bool),
    first (around z (i+1)) x ≠ first (around z (i+2)) y := by decide

end Overfull.V64.OutsideAttachments
