import Overfull.V64ApplicationsScaling
import Overfull.V64VertexDeletion

/-! Replace a vertex of R by a punctured copy of L, retaining every edge
label of R and every internal label of the inserted block. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V W E F : Type*} (R : Overfull.V64.Multigraph V E) (L : Overfull.V64.Multigraph W F)
variable [Fintype W] [Fintype E] [Fintype F] (v : V) (z : W)

abbrev ReplacementVertex := {x : V // x ≠ v} ⊕ {y : W // y ≠ z}

noncomputable def replacementProjection : ReplacementVertex v z → V
  | .inl x => x.val
  | .inr _ => v

noncomputable def otherAt (f : L.incidentEdges z) : {y : W // y ≠ z} :=
  if h : (L.ends f.val).1 = z then ⟨(L.ends f.val).2, fun eq => L.loopless f.val (h.trans eq.symm)⟩
  else ⟨(L.ends f.val).1,h⟩

omit [Fintype W] in
theorem otherAt_eq_iff (f : L.incidentEdges z) (y : {w : W // w ≠ z}) :
    L.otherAt z f = y ↔ L.Incident y.val f.val := by
  have hz := L.mem_incidentEdges.mp f.property
  have away := y.property
  unfold otherAt
  split <;> simp only [Subtype.ext_iff, Incident] <;> unfold Incident at hz <;> grind

variable (pairing : R.incidentEdges v ≃ L.incidentEdges z)

private noncomputable def replacedEnd (e : E) (x : V) (hx : R.Incident x e) :
    ReplacementVertex v z :=
  if h : x = v then .inr (L.otherAt z (pairing ⟨e,R.mem_incidentEdges.mpr (h ▸ hx)⟩))
  else .inl ⟨x,h⟩

omit [Fintype W] in
private theorem project_replacedEnd (e : E) (x : V) (hx : R.Incident x e) :
    replacementProjection v z (R.replacedEnd L v z pairing e x hx) = x := by
  by_cases eq : x = v <;> simp [replacedEnd, eq, replacementProjection]

noncomputable def replaceVertex :
    Overfull.V64.Multigraph (ReplacementVertex v z) (E ⊕ L.inducedEdges (univ.erase z)) where
  ends
    | .inl e => (R.replacedEnd L v z pairing e (R.ends e).1 (Or.inl rfl),
                 R.replacedEnd L v z pairing e (R.ends e).2 (Or.inr rfl))
    | .inr f =>
        (.inr ⟨(L.ends f.val).1,(mem_erase.mp (L.mem_inducedEdges.mp f.property).1).1⟩,
         .inr ⟨(L.ends f.val).2,(mem_erase.mp (L.mem_inducedEdges.mp f.property).2).1⟩)
  loopless
    | .inl e, same => R.loopless e
        ((R.project_replacedEnd L v z pairing e _ (Or.inl rfl)).symm.trans
          ((congrArg (replacementProjection v z) same).trans
            (R.project_replacedEnd L v z pairing e _ (Or.inr rfl))))
    | .inr f, same => L.loopless f.val (congrArg (fun y : {w : W // w ≠ z} => y.val)
        (Sum.inr.inj same))

local notation "S" => R.replaceVertex L v z pairing

theorem project_old_ends (e : E) :
    Prod.map (replacementProjection v z) (replacementProjection v z) ((S).ends (.inl e)) =
      R.ends e :=
  Prod.ext (R.project_replacedEnd L v z pairing e _ (Or.inl rfl))
    (R.project_replacedEnd L v z pairing e _ (Or.inr rfl))

omit [Fintype W] in
private theorem inl_replacedEnd (e : E) (x : V) (hx : R.Incident x e) (u : {x : V // x ≠ v}) :
    Sum.inl u = R.replacedEnd L v z pairing e x hx ↔ u.val = x := by
  constructor
  · intro eq
    exact (congrArg (replacementProjection v z) eq).trans (R.project_replacedEnd L v z pairing e x hx)
  · intro eq
    subst x
    simp [replacedEnd, u.property]

theorem left_incident_old_iff (u : {x : V // x ≠ v}) (e : E) :
    (S).Incident (.inl u) (.inl e) ↔ R.Incident u.val e := by
  unfold Incident
  exact or_congr (R.inl_replacedEnd L v z pairing e _ (Or.inl rfl) u)
    (R.inl_replacedEnd L v z pairing e _ (Or.inr rfl) u)

theorem left_not_incident_internal (u : {x : V // x ≠ v}) (f : L.inducedEdges (univ.erase z)) :
    ¬ (S).Incident (.inl u) (.inr f) := by
  simp [Incident, replaceVertex]

theorem right_incident_internal_iff (y : {w : W // w ≠ z}) (f : L.inducedEdges (univ.erase z)) :
    (S).Incident (.inr y) (.inr f) ↔ L.Incident y.val f.val := by
  simp [Incident, replaceVertex, Subtype.ext_iff]

theorem right_incident_old_iff (y : {w : W // w ≠ z}) (e : E) :
    (S).Incident (.inr y) (.inl e) ↔
      ∃ h : R.Incident v e, L.Incident y.val (pairing ⟨e,R.mem_incidentEdges.mpr h⟩).val := by
  classical
  by_cases inc : R.Incident v e
  · have eq : (S).Incident (.inr y) (.inl e) ↔
        y = L.otherAt z (pairing ⟨e,R.mem_incidentEdges.mpr inc⟩) := by
      rcases inc with h | h
      · have other : (R.ends e).2 ≠ v := fun eq => R.loopless e (h.symm.trans eq.symm)
        simp [Incident,replaceVertex,replacedEnd,dite_eq_left h.symm,dite_eq_right other]
      · have other : (R.ends e).1 ≠ v := fun eq => R.loopless e (eq.trans h)
        simp [Incident,replaceVertex,replacedEnd,dite_eq_left h.symm,dite_eq_right other]
    rw [eq, eq_comm, L.otherAt_eq_iff]
    exact ⟨fun h => ⟨inc,h⟩, fun ⟨_,h⟩ => h⟩
  · have left : (R.ends e).1 ≠ v := fun h => inc (Or.inl h.symm)
    have right : (R.ends e).2 ≠ v := fun h => inc (Or.inr h.symm)
    have no : ¬ (S).Incident (.inr y) (.inl e) := by
      simp [Incident,replaceVertex,replacedEnd,dite_eq_right left,dite_eq_right right]
    exact ⟨fun h => (no h).elim, fun ⟨h,_⟩ => (inc h).elim⟩

private theorem internal_iff (f : F) :
    f ∈ L.inducedEdges (univ.erase z) ↔ ¬ L.Incident z f := by
  simp [Incident, eq_comm]

/-- Every label of L maps either to its internal copy or to the old edge
paired with it at the puncture. -/
noncomputable def insertedLabel (f : F) : E ⊕ L.inducedEdges (univ.erase z) :=
  if h : L.Incident z f then .inl (pairing.symm ⟨f,L.mem_incidentEdges.mpr h⟩).val
  else .inr ⟨f,(L.internal_iff z f).mpr h⟩

theorem insertedLabel_injective : Function.Injective (R.insertedLabel L v z pairing) := by
  intro f g same
  by_cases hf : L.Incident z f <;> by_cases hg : L.Incident z g
  · simp only [insertedLabel, dite_eq_left hf, dite_eq_left hg, Sum.inl.injEq] at same
    exact congrArg (fun e : L.incidentEdges z => e.val) (pairing.symm.injective (Subtype.ext same))
  · simp [insertedLabel,hf,hg] at same
  · simp [insertedLabel,hf,hg] at same
  · simpa [insertedLabel,hf,hg,Subtype.ext_iff] using same

theorem right_incident_inserted_iff (y : {w : W // w ≠ z}) (f : F) :
    (S).Incident (.inr y) (R.insertedLabel L v z pairing f) ↔ L.Incident y.val f := by
  by_cases hf : L.Incident z f
  · simp only [insertedLabel, dite_eq_left hf, right_incident_old_iff]
    let b : L.incidentEdges z := ⟨f,L.mem_incidentEdges.mpr hf⟩
    have he := R.mem_incidentEdges.mp (pairing.symm b).property
    constructor
    · rintro ⟨_,h⟩
      change L.Incident y.val (pairing (pairing.symm b)).val at h
      simpa only [Equiv.apply_symm_apply] using h
    · intro h
      refine ⟨he,?_⟩
      change L.Incident y.val (pairing (pairing.symm b)).val
      simpa only [Equiv.apply_symm_apply] using h
  · simp only [insertedLabel, dite_eq_right hf, right_incident_internal_iff]

theorem left_incident_iff (u : {x : V // x ≠ v}) (e : E ⊕ L.inducedEdges (univ.erase z)) :
    (S).Incident (.inl u) e ↔ ∃ f, Sum.inl f = e ∧ R.Incident u.val f := by
  cases e with
  | inl e => simp [left_incident_old_iff]
  | inr f => simp [R.left_not_incident_internal L v z pairing]

theorem right_incident_iff (y : {w : W // w ≠ z}) (e : E ⊕ L.inducedEdges (univ.erase z)) :
    (S).Incident (.inr y) e ↔ ∃ f, R.insertedLabel L v z pairing f = e ∧ L.Incident y.val f := by
  constructor
  · intro incident
    cases e with
    | inr f =>
      have no := (L.internal_iff z f.val).mp f.property
      exact ⟨f.val,by simp [insertedLabel,no], (R.right_incident_internal_iff L v z pairing y f).mp incident⟩
    | inl e =>
      obtain ⟨h,inc⟩ := (R.right_incident_old_iff L v z pairing y e).mp incident
      let a : R.incidentEdges v := ⟨e,R.mem_incidentEdges.mpr h⟩
      have meets := L.mem_incidentEdges.mp (pairing a).property
      refine ⟨(pairing a).val,?_,inc⟩
      simp only [insertedLabel,dite_eq_left meets]
      exact congrArg Sum.inl (congrArg Subtype.val (pairing.symm_apply_apply a))
  · rintro ⟨f,rfl,inc⟩
    exact (R.right_incident_inserted_iff L v z pairing y f).mpr inc

private theorem size_except {A : Type*} [Fintype A] (a : A) :
    Fintype.card {b : A // b ≠ a} = Fintype.card A - 1 := by
  rw [Fintype.card_subtype_compl (· = a)]
  simp

theorem order_replaceVertex [Fintype V] : (S).order = R.order + L.order - 2 := by
  change Fintype.card (_ ⊕ _) = Fintype.card V + Fintype.card W - 2
  rw [Fintype.card_sum, size_except v, size_except z]
  have pv := Fintype.card_pos_iff.mpr ⟨v⟩
  have pz := Fintype.card_pos_iff.mpr ⟨z⟩
  omega

private theorem incidentEdges_eq_image {A B I J : Type*} [Fintype I] [Fintype J]
    (G : Overfull.V64.Multigraph A I) (K : Overfull.V64.Multigraph B J) (f : J → I) (x : A) (y : B)
    (h : ∀ i, G.Incident x i ↔ ∃ j, f j = i ∧ K.Incident y j) :
    G.incidentEdges x = (K.incidentEdges y).image f := by
  ext i
  rw [mem_incidentEdges,h,mem_image]
  constructor
  · rintro ⟨j,rfl,hj⟩
    exact ⟨j,K.mem_incidentEdges.mpr hj,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j,rfl,K.mem_incidentEdges.mp hj⟩

private theorem degree_of_incident_map {A B I J : Type*} [Fintype I] [Fintype J]
    (G : Overfull.V64.Multigraph A I) (K : Overfull.V64.Multigraph B J) (f : J → I)
    (inj : Function.Injective f) (x : A) (y : B)
    (h : ∀ i, G.Incident x i ↔ ∃ j, f j = i ∧ K.Incident y j) : G.degree x = K.degree y := by
  rw [degree, incidentEdges_eq_image G K f x y h, card_image_of_injective _ inj]
  rfl

theorem degree_replaceVertex_left (x : {u : V // u ≠ v}) : (S).degree (.inl x) = R.degree x.val :=
  degree_of_incident_map (S) R Sum.inl Sum.inl_injective _ _ (R.left_incident_iff L v z pairing x)

theorem degree_replaceVertex_right (y : {u : W // u ≠ z}) :
    (S).degree (.inr y) = L.degree y.val :=
  degree_of_incident_map (S) L _ (R.insertedLabel_injective L v z pairing) _ _
    (R.right_incident_iff L v z pairing y)

theorem regular_replaceVertex {d : ℕ} (hR : R.Regular d) (hL : L.Regular d) : (S).Regular d := by
  rintro (x | y)
  · exact (R.degree_replaceVertex_left L v z pairing x).trans (hR _)
  · exact (R.degree_replaceVertex_right L v z pairing y).trans (hL _)

omit [Fintype E] in
theorem joins_iff_incident_distinct (x y : V) (e : E) :
    R.Joins x y e ↔ x ≠ y ∧ R.Incident x e ∧ R.Incident y e := by
  obtain ⟨a,b,he⟩ : ∃ a b, R.ends e = (a,b) := ⟨_,_,rfl⟩
  have distinct : a ≠ b := by simpa [he] using R.loopless e
  simp only [Joins, Incident, he, Prod.mk.injEq]
  grind

private theorem multiplicity_incident_image {A B I J : Type*} [Fintype I] [Fintype J]
    (G : Overfull.V64.Multigraph A I) (K : Overfull.V64.Multigraph B J)
    (f : J → I) (inj : Function.Injective f) (x x' : A) (y y' : B) (neq : x ≠ x' ↔ y ≠ y')
    (h₁ : ∀ i, G.Incident x i ↔ ∃ j, f j = i ∧ K.Incident y j)
    (h₂ : ∀ i, G.Incident x' i ↔ ∃ j, f j = i ∧ K.Incident y' j) :
    G.multiplicity x x' = K.multiplicity y y' := by
  have eq : G.parallelEdges x x' = (K.parallelEdges y y').image f := by
    ext i
    simp only [parallelEdges, mem_filter, mem_univ, true_and, mem_image,
      joins_iff_incident_distinct, neq, h₁, h₂]
    constructor
    · rintro ⟨ne,⟨j,rfl,hj⟩,⟨j',eq,hj'⟩⟩
      exact ⟨j,⟨ne,hj,inj eq ▸ hj'⟩,rfl⟩
    · rintro ⟨j,⟨ne,hj,hj'⟩,rfl⟩
      exact ⟨ne,⟨j,rfl,hj⟩,⟨j,rfl,hj'⟩⟩
  rw [multiplicity, eq, card_image_of_injective _ inj]
  rfl

theorem multiplicity_replaceVertex_left (x x' : {u : V // u ≠ v}) :
    (S).multiplicity (.inl x) (.inl x') = R.multiplicity x.val x'.val := by
  apply multiplicity_incident_image _ _ Sum.inl Sum.inl_injective
  · simp [Subtype.ext_iff]
  · exact R.left_incident_iff L v z pairing x
  · exact R.left_incident_iff L v z pairing x'

theorem multiplicity_replaceVertex_right (y y' : {u : W // u ≠ z}) :
    (S).multiplicity (.inr y) (.inr y') = L.multiplicity y.val y'.val := by
  apply multiplicity_incident_image _ _ _ (R.insertedLabel_injective L v z pairing)
  · simp [Subtype.ext_iff]
  · exact R.right_incident_iff L v z pairing y
  · exact R.right_incident_iff L v z pairing y'

theorem multiplicity_replaceVertex_cross (x : {u : V // u ≠ v}) (y : {w : W // w ≠ z}) :
    (S).multiplicity (.inl x) (.inr y) ≤ L.multiplicity z y.val := by
  let g := R.insertedLabel L v z pairing
  have bound : (S).parallelEdges (.inl x) (.inr y) ⊆ (L.parallelEdges z y.val).image g := by
    intro e he
    obtain ⟨_,left,right⟩ := ((S).joins_iff_incident_distinct _ _ e).mp (mem_filter.mp he).2
    obtain ⟨a,rfl,_⟩ := (R.left_incident_iff L v z pairing _ _).mp left
    obtain ⟨inc,meets⟩ := (R.right_incident_old_iff L v z pairing y a).mp right
    let b : R.incidentEdges v := ⟨a,R.mem_incidentEdges.mpr inc⟩
    have puncture := L.mem_incidentEdges.mp (pairing b).property
    have join := (L.joins_iff_incident_distinct _ _ _).mpr ⟨y.property.symm,puncture,meets⟩
    refine mem_image.mpr ⟨(pairing b).val,mem_filter.mpr ⟨mem_univ _,join⟩,?_⟩
    simp only [g,insertedLabel,dite_eq_left puncture]
    exact congrArg Sum.inl (congrArg Subtype.val (pairing.symm_apply_apply b))
  exact (card_le_card bound).trans card_image_le

end Overfull.V64.Multigraph
