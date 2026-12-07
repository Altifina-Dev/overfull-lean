import Overfull.V64FiveLabelsCanonical
import Overfull.FiveExceptional

/-! The exceptional systems of lines 1658–1662 of the TeX and the structure
`FiveActual.Exceptional` of the existing development. On the labels `Fin 5`
a presentation `Exceptional B R` of a loopless edge set `R` gives the
paper's notion `IsExceptional B R.val univ`: the pentagon order colors the
ten edges in two Hamilton cycles, every forbidden part lies in one incidence
pair, and one pair at each label is a whole forbidden part. -/

namespace Overfull.V64.FiveLabels

open Finset ContractCircuit FiveCorners FiveActual
open RepairFive (Edge tail head red touches)
open scoped Classical
open private mem_bank from Overfull.FiveActual

variable {P E : Type*}

private theorem witness : ∀ (v : L) (b : Bool), ∃ j : Edge, touches v j = true ∧ red j = b := by
  decide

private theorem ends_ne : ∀ j : Edge, tail j ≠ head j := by decide

/-- The existing notion of an exceptional system is the paper's notion
(lines 1658–1662). -/
theorem isExceptional_of_exceptional (B : System L P E) (R : Finset E) (X : Exceptional B R)
    (loopless : ∀ e ∈ R, (B.left e).1 ≠ (B.right e).1) : IsExceptional B R.val univ := by
  have colorOf (v : L) (j : Edge) (f : E)
      (hf : f ∈ (actual B R).bank (X.order (tail j)) (X.order (head j)))
      (touch : touches v j = true) (b : Bool) (p : P)
      (same : ∀ (i : Edge) (g : E), g ∈ (actual B R).bank (X.order (tail i)) (X.order (head i)) →
        touches v i = true → red i = b → partAt B (X.order v) g = p)
      (hp : partAt B (X.order v) f = p) : red j = b := by
    obtain ⟨j', tj, rj⟩ := witness v b
    obtain ⟨g, hg⟩ := card_pos.mp (by
      rw [X.single _ _ (X.order.injective.ne (ends_ne j'))]; exact Nat.one_pos :
      0 < ((actual B R).bank (X.order (tail j')) (X.order (head j'))).card)
    have gp := same j' g hg tj rj
    have gc := X.refines v j' g hg tj
    have fc := X.refines v j f hf touch
    rw [gp] at gc
    rw [hp] at fc
    exact fc.symm.trans (gc.trans rj)
  refine ⟨pentagonColor X.order, pentagonColor_coloring _, by simp, ?_, ?_, isPentagon_red _,
    isPentagon_blue _, ?_, ?_⟩
  · intro e he
    exact ⟨mem_univ _, mem_univ _, loopless e he⟩
  · intro u _ v _ ne
    have eq : (actual B R).bank u v = R.filter (fun e => Joins B e u v) := by
      ext e
      rw [mem_bank, mem_filter]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ne, h.2⟩⟩
    rw [classSize, Multiset.countP_eq_card_filter, ← Finset.filter_val, ← Finset.card_def, ← eq]
    exact X.single u v ne
  · intro w _ p
    refine ⟨X.colorOfPart (X.order.symm w) p, ?_⟩
    intro e he
    have loop := loopless e he
    obtain ⟨j, hj⟩ := exists_bank B R X.order he loop
    have joined := ((mem_bank B R _ _ e).mp hj).2.2
    have col := edgeColor_of_joins B X.order joined
    constructor
    · intro eq
      have lab : (B.left e).1 = X.order (X.order.symm w) := by
        rw [eq, Equiv.apply_symm_apply]
      have r := X.refines (X.order.symm w) j e hj
        (touches_of_joins B X.order joined (Or.inl lab))
      rw [partAt_left B e lab, eq] at r
      rw [col]
      exact r.symm
    · intro eq
      have lab : (B.right e).1 = X.order (X.order.symm w) := by
        rw [eq, Equiv.apply_symm_apply]
      have r := X.refines (X.order.symm w) j e hj
        (touches_of_joins B X.order joined (Or.inr lab))
      rw [partAt_right B e loop lab, eq] at r
      rw [col]
      exact r.symm
  · intro w _
    obtain ⟨b, p, same⟩ := X.paired (X.order.symm w)
    refine ⟨b, p, ?_⟩
    have part := colorIsPart_of_banks B R X.order loopless (X.order.symm w) b p (by
      intro j f hf touch
      exact ⟨fun hp => colorOf _ j f hf touch b p same hp, fun col => same j f hf touch col⟩)
    rwa [Equiv.apply_symm_apply] at part

end Overfull.V64.FiveLabels
