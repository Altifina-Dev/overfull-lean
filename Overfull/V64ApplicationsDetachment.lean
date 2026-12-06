import Overfull.V64VertexReplacement

/-! Retain a chosen set of labeled edges and distribute the incidences at
one vertex among a specified set of tips. Splitting imposes no new conflict
on the inherited colors or matching memberships. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E I : Type*} (G : Overfull.V64.Multigraph V E) (z : V)

abbrev DetachedVertex (I : Type*) := {v : V // v ≠ z} ⊕ I

def detachProjection : DetachedVertex z I → V
  | .inl u => u.val
  | .inr _ => z

noncomputable def detachEnd (i : I) (v : V) : DetachedVertex z I :=
  if h : v = z then .inr i else .inl ⟨v,h⟩

theorem project_detachEnd (i : I) (v : V) : detachProjection z (detachEnd z i v) = v := by
  by_cases h : v = z <;> simp [detachEnd,h,detachProjection]

variable (A : Finset E) (assign : A → I)

noncomputable def detachVertex : Overfull.V64.Multigraph (DetachedVertex z I) A where
  ends e := Prod.map (detachEnd z (assign e)) (detachEnd z (assign e)) (G.ends e.val)
  loopless e eq := G.loopless e.val <|
    (project_detachEnd z (assign e) _).symm.trans ((congrArg (detachProjection z) eq).trans
      (project_detachEnd z (assign e) _))

local notation "H" => G.detachVertex z A assign

theorem order_detachVertex [Fintype V] [Fintype I] : (H).order = G.order - 1 + Fintype.card I := by
  change Fintype.card (_ ⊕ _) = Fintype.card V - 1 + Fintype.card I
  rw [Fintype.card_sum,Fintype.card_subtype_compl (· = z)]
  simp

theorem project_detachVertex_ends (e : A) :
    Prod.map (detachProjection z) (detachProjection z) ((H).ends e) = G.ends e.val :=
  Prod.ext (project_detachEnd z (assign e) _) (project_detachEnd z (assign e) _)

private theorem old_eq_detachEnd (u : {v : V // v ≠ z}) (i : I) (v : V) :
    Sum.inl u = detachEnd z i v ↔ u.val = v := by
  constructor
  · intro eq
    exact (congrArg (detachProjection z) eq).trans (project_detachEnd z i v)
  · rintro rfl
    simp [detachEnd,u.property]

private theorem tip_eq_detachEnd (i j : I) (v : V) :
    Sum.inr i = detachEnd z j v ↔ i = j ∧ z = v := by
  by_cases h : v = z
  · subst v
    simp [detachEnd]
  · simp [detachEnd,h,Ne.symm h]

theorem incident_detachVertex_old (u : {v : V // v ≠ z}) (e : A) :
    (H).Incident (.inl u) e ↔ G.Incident u.val e.val :=
  or_congr (old_eq_detachEnd z u (assign e) _) (old_eq_detachEnd z u (assign e) _)

theorem incident_detachVertex_tip (i : I) (e : A) :
    (H).Incident (.inr i) e ↔ assign e = i ∧ G.Incident z e.val := by
  change (_ = detachEnd z (assign e) _ ∨ _ = detachEnd z (assign e) _) ↔ _
  rw [tip_eq_detachEnd,tip_eq_detachEnd]
  simp only [Incident,← and_or_left,eq_comm (a := i)]

theorem project_detachVertex_incident {v : DetachedVertex z I} {e : A} (h : (H).Incident v e) :
    G.Incident (detachProjection z v) e.val := by
  cases v with
  | inl u => exact (G.incident_detachVertex_old z A assign u e).mp h
  | inr i => exact ((G.incident_detachVertex_tip z A assign i e).mp h).2

theorem proper_detachVertex {C : Type*} {c : E → C} (hc : G.Proper c) :
    (H).Proper (fun e => c e.val) := by
  intro v e f he hf same
  exact Subtype.ext (hc (G.project_detachVertex_incident z A assign he)
    (G.project_detachVertex_incident z A assign hf) same)

theorem colorable_detachVertex {d : ℕ} (h : G.Colorable d) : (H).Colorable d :=
  ⟨_,G.proper_detachVertex z A assign h.choose_spec⟩

theorem matchingCover_detachVertex [Fintype E] {t k : ℕ} (h : G.MatchingCover t k) :
    (H).MatchingCover t k := by
  obtain ⟨M,matching,occurs⟩ := h
  let N (i : Fin k) := (univ : Finset A).filter fun f => f.val ∈ M i
  have mem (i : Fin k) (f : A) : f ∈ N i ↔ f.val ∈ M i := by simp [N]
  refine ⟨N,?_,fun e => ?_⟩
  · intro i v e f he hf ei fi
    exact Subtype.ext (matching i ((mem i e).mp he) ((mem i f).mp hf)
      (G.project_detachVertex_incident z A assign ei) (G.project_detachVertex_incident z A assign fi))
  · simpa only [mem] using occurs e.val

private theorem card_filtered_labels {A : Finset E} (p : E → Prop) :
    ((univ : Finset A).filter fun e => p e.val).card = (A.filter p).card := by
  apply card_bij (fun e _ => e.val)
  · exact fun e he => mem_filter.mpr ⟨e.property,(mem_filter.mp he).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro e he
    exact ⟨⟨e,(mem_filter.mp he).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩,rfl⟩

theorem degree_detachVertex_old (u : {v : V // v ≠ z}) :
    (H).degree (.inl u) = (A.filter (G.Incident u.val)).card := by
  have eq : (H).incidentEdges (.inl u) = univ.filter (fun e : A => G.Incident u.val e.val) := by
    ext e
    simp [G.incident_detachVertex_old]
  rw [degree,eq,card_filtered_labels]

theorem degree_detachVertex_tip (i : I) :
    (H).degree (.inr i) = ((univ : Finset A).filter fun e => assign e = i ∧ G.Incident z e.val).card := by
  unfold degree
  congr 1
  ext e
  simp [G.incident_detachVertex_tip]

theorem multiplicity_detachVertex_old (u v : {w : V // w ≠ z}) :
    (H).multiplicity (.inl u) (.inl v) = (A.filter (G.Joins u.val v.val)).card := by
  have eq : (H).parallelEdges (.inl u) (.inl v) = univ.filter (fun e : A => G.Joins u.val v.val e.val) := by
    ext e
    simp [parallelEdges,joins_iff_incident_distinct,G.incident_detachVertex_old,Subtype.ext_iff]
  rw [multiplicity,eq,card_filtered_labels]

theorem multiplicity_detachVertex_cross (u : {w : V // w ≠ z}) (i : I) :
    (H).multiplicity (.inl u) (.inr i) =
      ((univ : Finset A).filter fun e => assign e = i ∧ G.Joins z u.val e.val).card := by
  unfold multiplicity
  congr 1
  ext e
  simp [parallelEdges,joins_iff_incident_distinct,G.incident_detachVertex_old,G.incident_detachVertex_tip,
    u.property.symm,and_comm,and_assoc]

theorem multiplicity_detachVertex_tips (i j : I) : (H).multiplicity (.inr i) (.inr j) = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨ne,hi,hj⟩ := ((H).joins_iff_incident_distinct _ _ e).mp (mem_filter.mp he).2
  exact ne (congrArg Sum.inr (((G.incident_detachVertex_tip z A assign i e).mp hi).1.symm.trans
    ((G.incident_detachVertex_tip z A assign j e).mp hj).1))

/-- Every preserved old edge keeps both ends away from the split vertex.
Restricting a coloring therefore recovers a coloring of the old puncture. -/
theorem colorable_vertexDeletion_of_detachVertex [Fintype V] [Fintype E] {d : ℕ}
    (retain : G.inducedEdges (univ.erase z) ⊆ A) (h : (H).Colorable d) :
    (G.vertexDeletion z).Colorable d := by
  obtain ⟨c,hc⟩ := h
  let embed (e : G.inducedEdges (univ.erase z)) : A := ⟨e.val,retain e.property⟩
  refine ⟨c ∘ embed,?_⟩
  intro v e f he hf same
  let u : {w : V // w ≠ z} := ⟨v.val,(mem_erase.mp v.property).1⟩
  have hit (a : G.inducedEdges (univ.erase z)) (ha : (G.vertexDeletion z).Incident v a) :
      (H).Incident (.inl u) (embed a) :=
    (G.incident_detachVertex_old z A assign u _).mpr ((G.incident_inducedOn_iff v a).mp ha)
  exact Subtype.ext (congrArg (fun i : A => i.val) (hc (hit e he) (hit f hf) same))

end Overfull.V64.Multigraph
