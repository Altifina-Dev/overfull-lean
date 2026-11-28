import Overfull.FiveActual
import Overfull.RepairClasses

/-! Derive normalization and tight-star hypotheses directly from the
original five-label edge inventory and native irreducibility. -/

namespace Overfull.FiveActual

open Finset ContractCircuit FiveCorners
open private class_good from Overfull.RepairClasses
open private positive from Overfull.FourContract

/-- Splitting forbidden parts preserves all cut inequalities of a
residual edge inventory. The refinement can be arbitrary. -/
theorem split_admissible {V P Q E : Type*} (A : System V P E)
    (f : V → P → Q) (bag : Multiset E) (h : Admissible (FourLabel.changeParts A f) bag) :
    Admissible A bag := by
  classical
  intro s p
  let H := FourLabel.changeParts A f
  let q := FourLabel.partMap f p
  have preserve (e : E) (hit : portMark A p e = true) : portMark H q e = true := by
    rcases (show A.left e=p ∨ A.right e=p by simpa [portMark] using hit) with l | r
    · have hl : H.left e=q := congrArg (FourLabel.partMap f) l
      simp [portMark,hl]
    · have hr : H.right e=q := congrArg (FourLabel.partMap f) r
      simp [portMark,hr]
  have step : ∀ a b m n : Bool, (m=true → n=true) → score a b n ≤ score a b m := by decide
  have mono (es : Multiset E) : slack H es s (portMark H q) ≤ slack A es s (portMark A p) := by
    induction es using Multiset.induction_on with
    | empty => simp [slack]
    | cons e rest ih =>
      simp only [slack,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
      exact add_le_add (step _ _ _ _ (preserve e)) ih
  exact (h s q).trans (mono bag)

/-- A nonempty compatible decomposition always has a removable circuit. -/
theorem reducible_of_decomposed {P E : Type*} (A : System L P E) (es : Finset E) (pos : es.Nonempty)
    (h : HasDecomposition A es.val) : Reducible A es := by
  obtain ⟨cs,eq⟩ := h
  cases cs with
  | nil =>
    obtain ⟨e,he⟩ := pos
    have emp : es.val = 0 := by simpa using eq.symm
    exact False.elim (by have hit : e ∈ es.val := he; simp [emp] at hit)
  | cons c cs =>
    refine ⟨c,(cs.map Circuit.edges).sum,?_,positive c.walk,(class_good A cs).1⟩
    simpa only [List.map_cons,List.sum_cons,add_comm] using eq

/-- A positive irreducible five-label system has only its own nontrivial
tight stars, using the four-label theorem on each side of any other tight cut. -/
theorem stars_of_irreducible {P E : Type} (A : System L P E) (es : Finset E)
    (pos : es.Nonempty) (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1)
    (even : EvenCuts A es.val) (adm : Admissible A es.val) (irr : ¬Reducible A es) :
    FourLabel.TightStarsOn A es.val univ := by
  classical
  have good : FourContract.Instance A es univ := ⟨fun _ _ => ⟨mem_univ _,mem_univ _⟩,loopless,even,adm⟩
  intro s p active zero
  by_contra bad
  obtain ⟨shore⟩ := FourContract.shore_of_nonstar A es univ good s p active zero bad
  exact irr (reducible_of_decomposed A es pos
    (FourContract.five_label_tight_cut A es univ (by simp) good shore))

/-- In the complete-support branch of the five-label lemma, original
admissibility, even cuts and irreducibility suffice for the corner
classification after the manuscript's half-degree coarsening. -/
theorem normalized_terminal {P E : Type} (A : System L P E) (es : Finset E)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1)
    (complete : ∀ v u : L, v≠u → ∃ e ∈ es, joins A e v u)
    (adm : Admissible A es.val) (even : EvenCuts A es.val) (irr : ¬Reducible A es) :
    Terminal (actual (FourLabel.normalized A es.val) es) := by
  let H := FourLabel.normalized A es.val
  have hadm := FourLabel.normalized_admissible A es.val loopless adm
  have hirr : ¬Reducible H es := by
    rintro ⟨c,rest,eq,positive,ha⟩
    obtain ⟨d,hedges⟩ := FourLabel.lift_changed_circuit A _ c
    exact irr ⟨d,rest,hedges.symm ▸ eq,hedges.symm ▸ positive,split_admissible A _ rest ha⟩
  obtain ⟨e,he,_⟩ := complete 0 1 (by decide)
  exact terminal_of_irreducible H es loopless complete hadm even
    (FourLabel.normalized_complemented A es.val loopless)
    (stars_of_irreducible H es ⟨e,he⟩ loopless even hadm hirr) hirr

end Overfull.FiveActual
