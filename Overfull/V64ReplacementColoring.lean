import Overfull.V64VertexReplacement

/-! A factorization of the inserted graph determines one fixed map
from replacement labels to old labels. Pulling back colors and perfect
matchings along this map extends both through the specified pairing. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V W E F : Type*} (R : Overfull.V64.Multigraph V E) (L : Overfull.V64.Multigraph W F)
variable [Fintype W] [Fintype E] [Fintype F] (v : V) (z : W)
variable (pairing : R.incidentEdges v ≃ L.incidentEdges z)
local notation "S" => R.replaceVertex L v z pairing

omit [Fintype W] in
noncomputable def factorBoundaryEquiv {d : ℕ} (a : F → Fin d) (proper : L.Proper a)
    (covers : ∀ w i, ∃ f, L.Incident w f ∧ a f = i) : L.incidentEdges z ≃ Fin d := by
  apply Equiv.ofBijective (fun f => a f.val)
  constructor
  · intro f g same
    exact Subtype.ext (proper (L.mem_incidentEdges.mp f.property)
      (L.mem_incidentEdges.mp g.property) same)
  · intro i
    obtain ⟨f,inc,eq⟩ := covers z i
    exact ⟨⟨f,L.mem_incidentEdges.mpr inc⟩,eq⟩

variable {d : ℕ} (a : F → Fin d) (proper : L.Proper a)
variable (covers : ∀ w i, ∃ f, L.Incident w f ∧ a f = i)

noncomputable def pairedFactor : Fin d ≃ R.incidentEdges v :=
  (L.factorBoundaryEquiv z a proper covers).symm.trans pairing.symm

noncomputable def replacementParentLabel : E ⊕ L.inducedEdges (univ.erase z) → E
  | .inl e => e
  | .inr f => (R.pairedFactor L v z pairing a proper covers (a f.val)).val

local notation "φ" => R.pairedFactor L v z pairing a proper covers
local notation "p" => R.replacementParentLabel L v z pairing a proper covers

theorem replacementParentLabel_inserted (f : F) :
    p (R.insertedLabel L v z pairing f) = (φ (a f)).val := by
  by_cases inc : L.Incident z f
  · let t : L.incidentEdges z := ⟨f,L.mem_incidentEdges.mpr inc⟩
    have eq := (L.factorBoundaryEquiv z a proper covers).symm_apply_apply t
    change (L.factorBoundaryEquiv z a proper covers).symm (a f) = t at eq
    simp only [insertedLabel, dite_eq_left inc, replacementParentLabel, pairedFactor,
      Equiv.trans_apply]
    exact (congrArg (fun t : L.incidentEdges z => (pairing.symm t).val) eq).symm
  · simp [insertedLabel, inc, replacementParentLabel]

/-- Every prescribed coloring, with an arbitrary palette, is unchanged on
the old edge labels. -/
theorem proper_replacement_extension {C : Type*} {c : E → C} (hc : R.Proper c) :
    (S).Proper (c ∘ p) := by
  rintro (x | y) e f he hf same
  · obtain ⟨i,rfl,hi⟩ := (R.left_incident_iff L v z pairing _ _).mp he
    obtain ⟨j,rfl,hj⟩ := (R.left_incident_iff L v z pairing _ _).mp hf
    exact congrArg Sum.inl (hc hi hj same)
  · obtain ⟨i,rfl,hi⟩ := (R.right_incident_iff L v z pairing _ _).mp he
    obtain ⟨j,rfl,hj⟩ := (R.right_incident_iff L v z pairing _ _).mp hf
    simp only [Function.comp_apply, replacementParentLabel_inserted] at same
    have eq := hc (R.mem_incidentEdges.mp (φ (a i)).property)
      (R.mem_incidentEdges.mp (φ (a j)).property) same
    exact congrArg _ (proper hi hj ((φ).injective (Subtype.ext eq)))

theorem colorable_replaceVertex {k d : ℕ} (hR : R.Colorable k) (hL : L.OneFactorization d) :
    (S).Colorable k := by
  obtain ⟨c,hc⟩ := hR
  obtain ⟨b,hb,cover⟩ := hL
  exact ⟨_,R.proper_replacement_extension L v z pairing b hb cover hc⟩

/-- A fixed lift simultaneously handles every matching in an indexed family. -/
noncomputable def liftReplacementMatching (M : Finset E) : Finset (E ⊕ L.inducedEdges (univ.erase z)) :=
  univ.filter fun e => p e ∈ M

local notation "liftM" => R.liftReplacementMatching L v z pairing a proper covers

private theorem mem_liftReplacementMatching (M : Finset E) (e) : e ∈ liftM M ↔ p e ∈ M := by
  simp [liftReplacementMatching]

theorem liftReplacementMatching_perfect {M : Finset E} (hM : R.IsPerfectMatching M) :
    (S).IsPerfectMatching (liftM M) := by
  obtain ⟨m,hm,atv⟩ := hM.2 v
  let t : R.incidentEdges v := ⟨m,R.mem_incidentEdges.mpr atv⟩
  have factor : ∀ j, (φ j).val ∈ M ↔ j = (φ).symm t := by
    intro j
    constructor
    · intro belongs
      apply (φ).injective
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext (hM.1 belongs hm (R.mem_incidentEdges.mp (φ j).property) atv)
    · rintro rfl
      simpa only [Equiv.apply_symm_apply] using hm
  have member : ∀ f, R.insertedLabel L v z pairing f ∈ liftM M ↔ a f = (φ).symm t := by
    intro f
    rw [mem_liftReplacementMatching, replacementParentLabel_inserted, factor]
  constructor
  · rintro (x | y) e f he hf incE incF
    · obtain ⟨i,rfl,hi⟩ := (R.left_incident_iff L v z pairing _ _).mp incE
      obtain ⟨j,rfl,hj⟩ := (R.left_incident_iff L v z pairing _ _).mp incF
      exact congrArg Sum.inl (hM.1 ((mem_liftReplacementMatching ..).mp he)
        ((mem_liftReplacementMatching ..).mp hf) hi hj)
    · obtain ⟨i,rfl,hi⟩ := (R.right_incident_iff L v z pairing _ _).mp incE
      obtain ⟨j,rfl,hj⟩ := (R.right_incident_iff L v z pairing _ _).mp incF
      exact congrArg _ (proper hi hj (((member i).mp he).trans ((member j).mp hf).symm))
  · rintro (x | y)
    · obtain ⟨i,hin,hi⟩ := hM.2 x.val
      exact ⟨.inl i,(mem_liftReplacementMatching ..).mpr hin,
        (R.left_incident_old_iff L v z pairing _ _).mpr hi⟩
    · obtain ⟨i,hi,eq⟩ := covers y.val ((φ).symm t)
      exact ⟨_,(member i).mpr eq,(R.right_incident_inserted_iff L v z pairing _ _).mpr hi⟩

theorem perfectMatchingCover_replaceVertex {t k d : ℕ}
    (hR : R.PerfectMatchingCover t k) (hL : L.OneFactorization d) :
    (S).PerfectMatchingCover t k := by
  obtain ⟨M,perfect,occurs⟩ := hR
  obtain ⟨b,good,hit⟩ := hL
  let lift := R.liftReplacementMatching L v z pairing b good hit
  refine ⟨fun i => lift (M i),fun i => R.liftReplacementMatching_perfect L v z pairing
    b good hit (perfect i),?_⟩
  intro e
  simpa only [lift, mem_liftReplacementMatching] using occurs (R.replacementParentLabel L v z pairing b good hit e)

end Overfull.V64.Multigraph
