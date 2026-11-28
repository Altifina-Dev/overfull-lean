import Overfull.FiveDeletion

/-! Multiplicity one for the complete-support branch of the five-label
lemma, derived from actual physical edge occurrences. -/

namespace Overfull.FiveActual

open Finset ContractCircuit FiveCorners
open RepairFive (Edge tail head red cutSlack)
open CircuitReduction (ownCut nontrivial)
open private canon_exists from Overfull.FiveWeights

namespace Chart

variable {P E : Type*} {A : System L P E} {es : Finset E} (C : Chart A es)

theorem strict_cuts
    (loopless : ∀ f∈es, (A.left f).1≠(A.right f).1) (adm : Admissible A es.val)
    (tight : FourLabel.TightStarsOn A es.val univ) (s : L → Bool) (v : L) (b : Bool)
    (nt : nontrivial s=true) (ns : ownCut s v=false) : 0<cutSlack C.weight s v b := by
  have ge := adm (C.side s) (C.endpoint v b)
  by_contra! nonpos
  have zero := le_antisymm ((C.physical_slack loopless s v b).trans_le nonpos) ge
  obtain ⟨t,form,agree⟩ := tight (C.side s) (C.endpoint v b) (mem_univ _) zero
  have noConst : ∀ b : Bool, nontrivial (fun _=>b)=false := by decide
  have beq : ∀ x y : L, (x==y) = decide (x=y) := by decide
  have stars : ∀ v : L, ownCut (fun x=>x==v) v=true ∧ ownCut (fun x=>!(x==v)) v=true := by decide
  rcases form with (rfl|rfl)|(rfl|rfl)
  · have eq : s=fun _=>false := by funext x; simpa [side] using agree (C.perm x) (mem_univ _)
    rw [eq,noConst] at nt; contradiction
  · have eq : s=fun _=>true := by funext x; simpa [side] using agree (C.perm x) (mem_univ _)
    rw [eq,noConst] at nt; contradiction
  · have eq : s=fun x=>x==v := by
      funext x; simpa [side,atLabel,endpoint,beq] using agree (C.perm x) (mem_univ _)
    rw [eq,(stars v).1] at ns; contradiction
  · have eq : s=fun x=>!(x==v) := by
      funext x; simpa [side,atLabel,endpoint,beq] using agree (C.perm x) (mem_univ _)
    rw [eq,(stars v).2] at ns; contradiction

/-- The five canonical failed deletions imply multiplicity one in all
ten physical classes of a charted irreducible system. -/
theorem weight_one
    (loopless : ∀ f∈es, (A.left f).1≠(A.right f).1)
    (complete : ∀ v u : L, v≠u → ∃ f∈es, joins A f v u)
    (adm : Admissible A es.val) (tight : FourLabel.TightStarsOn A es.val univ) (irr : ¬Reducible A es) :
    ∀ i, C.weight i=1 := by
  apply CircuitReduction.irreducible_multiplicity_one C.weight (C.positive_weight complete) (C.balanced loopless adm)
  · intro s v b
    rw [←C.physical_slack loopless]
    exact adm _ _
  · exact C.strict_cuts loopless adm tight
  · exact C.failed_removals loopless complete irr

end Chart

open private mem_bank from Overfull.FiveActual

theorem normalized_bank {P E : Type*} (A : System L P E) (es : Finset E) (u v : L) :
    (actual (FourLabel.normalized A es.val) es).bank u v = (actual A es).bank u v := by
  ext e
  simp only [mem_bank,joins,FourLabel.normalized,FourLabel.changeParts,FourLabel.partMap,Function.comp_apply]

theorem normalized_irreducible {P E : Type*} (A : System L P E) (es : Finset E) (irr : ¬Reducible A es) :
    ¬Reducible (FourLabel.normalized A es.val) es := by
  rintro ⟨c,rest,eq,positive,ha⟩
  obtain ⟨d,hedges⟩ := FourLabel.lift_changed_circuit A _ c
  exact irr ⟨d,rest,hedges.symm ▸ eq,hedges.symm ▸ positive,split_admissible A _ rest ha⟩

/-- A complete-support native irreducible five-label inventory has a
single original edge occurrence in each unordered label pair, for
arbitrary initial parallel multiplicities and forbidden-part sizes. -/
theorem native_multiplicity_one {P E : Type} (A : System L P E) (es : Finset E)
    (loopless : ∀ f∈es, (A.left f).1≠(A.right f).1)
    (complete : ∀ v u : L, v≠u → ∃ f∈es, joins A f v u)
    (adm : Admissible A es.val) (even : EvenCuts A es.val) (irr : ¬Reducible A es) :
    ∀ v u : L, v≠u → ((actual A es).bank v u).card=1 := by
  let H := FourLabel.normalized A es.val
  obtain ⟨C⟩ := chart_exists A es loopless complete adm even irr
  have hadm : Admissible H es.val := FourLabel.normalized_admissible A es.val loopless adm
  have hirr : ¬Reducible H es := normalized_irreducible A es irr
  obtain ⟨f,hf,_⟩ := complete 0 1 (by decide)
  have tight := stars_of_irreducible H es ⟨f,hf⟩ loopless even hadm hirr
  have one := C.weight_one loopless complete hadm tight hirr
  intro v u vu
  obtain ⟨i,forward|backward⟩ := canon_exists (C.perm.symm v) (C.perm.symm u) (C.perm.symm.injective.ne vu)
  · obtain ⟨t,h⟩ := forward
    have eq := one i
    change ((actual H es).bank (C.perm (tail i)) (C.perm (head i))).card=1 at eq
    simpa [H,t,h,normalized_bank] using eq
  · obtain ⟨t,h⟩ := backward
    have eq := one i
    change ((actual H es).bank (C.perm (tail i)) (C.perm (head i))).card=1 at eq
    rw [(actual H es).symm] at eq
    simpa [H,t,h,normalized_bank] using eq

end Overfull.FiveActual
