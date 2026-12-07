import Overfull.V64FiveLabelsExceptionalSystem
import Overfull.V64FiveLabelsTransport

/-! The notion `FiveActual.ExceptionalOn` of the existing development is the
paper's notion of an exceptional system (lines 1658–1662 of the TeX): for a
set `R` of distinct loopless edges on the label set `T`, the statement
`ExceptionalOn A T R` holds if and only if `IsExceptional A R.val T`. -/

namespace Overfull.V64.FiveLabels

open Finset ContractCircuit FiveCorners FiveActual
open RepairFive (Edge tail head red touches)
open scoped Classical
open private mem_bank from Overfull.FiveActual
open private at_coordinate coordinate_at from Overfull.FiveLabelDecomposition

variable {V P E : Type*}

private theorem red_cases : ∀ j : Edge,
    (red j = true ↔ (head j = tail j + 1 ∨ tail j = head j + 1)) ∧ tail j ≠ head j := by decide

/-- An exceptional system in the sense of the existing development is one in
the sense of the paper. -/
theorem isExceptional_of_exceptionalOn (A : System V P E) (T : Finset V) (R : Finset E)
    (supported : ∀ e ∈ R, (A.left e).1 ∈ T ∧ (A.right e).1 ∈ T)
    (loopless : ∀ e ∈ R, (A.left e).1 ≠ (A.right e).1) (h : ExceptionalOn A T R) :
    IsExceptional A R.val T := by
  obtain ⟨order, ⟨X⟩⟩ := h
  have X' : Exceptional (canonicalSystem A order id) R := X
  have back := exceptional_transport A order id R.val supported
    (isExceptional_of_exceptional _ R X' (fun e he eq =>
      loopless e he (coordinate_inj order (supported e he).1 (supported e he).2 eq)))
  rwa [Multiset.map_id] at back

/-- An exceptional system in the sense of the paper is one in the sense of
the existing development: the red Hamilton cycle gives the pentagon order. -/
theorem exceptionalOn_of_isExceptional (A : System V P E) (T : Finset V) (R : Finset E)
    (h : IsExceptional A R.val T) : ExceptionalOn A T R := by
  obtain ⟨col, coloring, _, simple, single, ⟨σ, hσ⟩, _, pairs, whole⟩ := h
  obtain ⟨B, hB⟩ : ∃ B : System L P E, B = FourContract.rename (coordinate σ) A := ⟨_, rfl⟩
  have labelIff {x : V} (hx : x ∈ T) (v : L) : coordinate σ x = v ↔ x = (σ v).val := by
    constructor
    · intro eq
      rw [← eq]
      exact (at_coordinate σ x hx).symm
    · intro eq
      rw [eq]
      exact coordinate_at σ v
  have joinsIff (e : E) (he : e ∈ R) (v u : L) :
      joins B e v u ↔ Joins A e (σ v).val (σ u).val := by
    obtain ⟨sl, sr, _⟩ := simple e he
    subst hB
    change (coordinate σ (A.left e).1 = v ∧ coordinate σ (A.right e).1 = u) ∨
      (coordinate σ (A.left e).1 = u ∧ coordinate σ (A.right e).1 = v) ↔ _
    rw [labelIff sl, labelIff sr, labelIff sl, labelIff sr]
    rfl
  have classColor (i : Edge) : col (σ (tail i)).val (σ (head i)).val = red i := by
    obtain ⟨iff, ne⟩ := red_cases i
    have spec := hσ (tail i) (head i) ne
    cases hr : red i
    · cases hc : col (σ (tail i)).val (σ (head i)).val
      · rfl
      · rw [hr] at iff
        exact Bool.noConfusion (iff.mpr (spec.mp hc))
    · rw [hr] at iff
      exact spec.mpr (iff.mp rfl)
  have incidence (v : L) (i : Edge) (f : E) (hf : f ∈ (actual B R).bank (tail i) (head i))
      (touch : touches v i = true) :
      edgeColor A col f = red i ∧
        (((A.left f).1 = (σ v).val ∧ partAt B v f = (A.left f).2) ∨
          ((A.right f).1 = (σ v).val ∧ partAt B v f = (A.right f).2)) := by
    obtain ⟨inR, ne, joined⟩ := (mem_bank B R _ _ f).mp hf
    obtain ⟨sl, sr, _⟩ := simple f inR
    have tv : tail i = v ∨ head i = v := by simpa [touches] using touch
    have ports : (B.left f).1 = coordinate σ (A.left f).1 ∧ (B.left f).2 = (A.left f).2 ∧
        (B.right f).1 = coordinate σ (A.right f).1 ∧ (B.right f).2 = (A.right f).2 := by
      subst hB
      exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨labL, partL, labR, partR⟩ := ports
    rcases joined with ⟨l, r⟩ | ⟨l, r⟩
    · have loopB : (B.left f).1 ≠ (B.right f).1 := by rw [l, r]; exact ne
      have la : (A.left f).1 = (σ (tail i)).val := (labelIff sl _).mp (labL.symm.trans l)
      have ra : (A.right f).1 = (σ (head i)).val := (labelIff sr _).mp (labR.symm.trans r)
      refine ⟨by unfold edgeColor; rw [la, ra]; exact classColor i, ?_⟩
      rcases tv with rfl | rfl
      · exact Or.inl ⟨la, (partAt_left B f l).trans partL⟩
      · exact Or.inr ⟨ra, (partAt_right B f loopB r).trans partR⟩
    · have loopB : (B.left f).1 ≠ (B.right f).1 := by rw [l, r]; exact ne.symm
      have la : (A.left f).1 = (σ (head i)).val := (labelIff sl _).mp (labL.symm.trans l)
      have ra : (A.right f).1 = (σ (tail i)).val := (labelIff sr _).mp (labR.symm.trans r)
      refine ⟨by unfold edgeColor; rw [la, ra, coloring]; exact classColor i, ?_⟩
      rcases tv with rfl | rfl
      · exact Or.inr ⟨ra, (partAt_right B f loopB r).trans partR⟩
      · exact Or.inl ⟨la, (partAt_left B f l).trans partL⟩
  refine ⟨σ, ?_⟩
  rw [← hB]
  refine ⟨⟨Equiv.refl L, ?_, fun v p => Classical.choose (pairs (σ v).val (σ v).property p),
    ?_, ?_⟩⟩
  · intro v u vu
    have one := single (σ v).val (σ v).property (σ u).val (σ u).property
      (fun eq => vu (σ.injective (Subtype.ext eq)))
    have eq : (actual B R).bank v u = R.filter (fun e => Joins A e (σ v).val (σ u).val) := by
      ext e
      rw [mem_bank, mem_filter]
      exact ⟨fun h => ⟨h.1, (joinsIff e h.1 v u).mp h.2.2⟩,
        fun h => ⟨h.1, vu, (joinsIff e h.1 v u).mpr h.2⟩⟩
    rw [classSize, Multiset.countP_eq_card_filter, ← Finset.filter_val, ← Finset.card_def,
      ← eq] at one
    exact one
  · intro v i f hf touch
    obtain ⟨colr, at' | at'⟩ := incidence v i f hf touch
    · have spec := (Classical.choose_spec (pairs (σ v).val (σ v).property (partAt B v f))
        f ((mem_bank B R _ _ f).mp hf).1).1 (Prod.ext at'.1 at'.2.symm)
      exact spec.symm.trans colr
    · have spec := (Classical.choose_spec (pairs (σ v).val (σ v).property (partAt B v f))
        f ((mem_bank B R _ _ f).mp hf).1).2 (Prod.ext at'.1 at'.2.symm)
      exact spec.symm.trans colr
  · intro v
    obtain ⟨b, p, part⟩ := whole (σ v).val (σ v).property
    refine ⟨b, p, ?_⟩
    intro i f hf touch isB
    change partAt B v f = p
    obtain ⟨colr, at' | at'⟩ := incidence v i f hf touch
    · rw [at'.2]
      exact ((part f ((mem_bank B R _ _ f).mp hf).1).1 at'.1).mpr (colr.trans isB)
    · rw [at'.2]
      exact ((part f ((mem_bank B R _ _ f).mp hf).1).2 at'.1).mpr (colr.trans isB)

/-- The existing notion of an exceptional system is the paper's notion
(lines 1658–1662). -/
theorem exceptionalOn_iff (A : System V P E) (T : Finset V) (R : Finset E)
    (supported : ∀ e ∈ R, (A.left e).1 ∈ T ∧ (A.right e).1 ∈ T)
    (loopless : ∀ e ∈ R, (A.left e).1 ≠ (A.right e).1) :
    ExceptionalOn A T R ↔ IsExceptional A R.val T :=
  ⟨isExceptional_of_exceptionalOn A T R supported loopless,
    exceptionalOn_of_isExceptional A T R⟩

end Overfull.V64.FiveLabels
