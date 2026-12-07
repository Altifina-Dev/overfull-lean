import Overfull.V64SwitchLinks

/-! The detachment of the large links (proof of Theorem 4.1, TeX lines 2060–2076).
"For every edge `e = uv` in a large link `E_J(u,V_i)`, replace its endpoint `v`
by a new degree-one vertex `x_e`, assign `x_e` label `i`, and record `v` as its
original recipient. Use distinct vertices `x_e` for distinct edges `e`."

The construction is made for an arbitrary multigraph with labels. The detached
graph has the same copies; its vertices are the old vertices and one private
end for each copy of a large link. The recipient of a private end is the old
end that it replaces, and every other vertex is its own recipient. The label
of a vertex of the detached graph is the label of its recipient. -/

set_option autoImplicit false

namespace Overfull.V64

open Finset
open scoped Classical

namespace Multigraph

variable {W F : Type*} [Fintype F] (H : Multigraph W F) {k : ℕ} (lab : W → Option (Fin k))
  (a : ℝ) (D : ℕ)

/-- The copies of the large links at the exceptional vertices. -/
noncomputable def largeCopies : Finset F :=
  univ.filter fun e => ∃ u i, lab u = none ∧ H.LargeLink lab a D u i ∧ e ∈ H.link lab u i

theorem mem_largeCopies {e : F} : e ∈ H.largeCopies lab a D ↔
    ∃ u i, lab u = none ∧ H.LargeLink lab a D u i ∧ e ∈ H.link lab u i := by
  rw [largeCopies,mem_filter]
  exact and_iff_right (mem_univ _)

/-- A copy of a large link has exactly one end in the exceptional set. -/
theorem largeCopies_ends {e : F} (h : e ∈ H.largeCopies lab a D) :
    (lab (H.ends e).1 = none ∧ lab (H.ends e).2 ≠ none) ∨
      (lab (H.ends e).1 ≠ none ∧ lab (H.ends e).2 = none) := by
  obtain ⟨u,i,hu,_,he⟩ := (H.mem_largeCopies lab a D).mp h
  obtain ⟨inc,tag⟩ := (H.mem_link lab).mp he
  have other := H.otherEnd_incident u e
  have ne := H.otherEnd_ne inc
  have far : lab (H.otherEnd u e) ≠ none := by
    rw [tag]
    exact Option.some_ne_none i
  rcases inc with h1 | h2
  · rcases other with o | o
    · exact (ne (o.trans h1.symm)).elim
    · left
      rw [← h1,← o]
      exact ⟨hu,far⟩
  · rcases other with o | o
    · right
      rw [← h2,← o]
      exact ⟨far,hu⟩
    · exact (ne (o.trans h2.symm)).elim

/-- At an exceptional vertex the copies of the large links are those that lie
in a large link of this vertex. -/
theorem mem_largeCopies_iff_of_incident {u : W} (hu : lab u = none) {e : F}
    (inc : H.Incident u e) : e ∈ H.largeCopies lab a D ↔
      ∃ i, lab (H.otherEnd u e) = some i ∧ H.LargeLink lab a D u i := by
  constructor
  · intro h
    obtain ⟨u',i,hu',large,he⟩ := (H.mem_largeCopies lab a D).mp h
    obtain ⟨inc',tag⟩ := (H.mem_link lab).mp he
    rcases H.eq_or_eq_otherEnd inc' inc with eq | eq
    · rw [eq]
      exact ⟨i,tag,large⟩
    · rw [eq,tag] at hu
      exact (Option.some_ne_none i hu).elim
  · rintro ⟨i,tag,large⟩
    exact (H.mem_largeCopies lab a D).mpr ⟨u,i,hu,large,(H.mem_link lab).mpr ⟨inc,tag⟩⟩

/-- The copies at an exceptional vertex outside the large links are those
that are not copies of large links. -/
theorem mem_outsideLarge_iff {u : W} (hu : lab u = none) {e : F} :
    e ∈ H.outsideLarge lab a D u ↔ H.Incident u e ∧ e ∉ H.largeCopies lab a D := by
  rw [mem_outsideLarge]
  constructor
  · rintro ⟨inc,outside⟩
    exact ⟨inc,fun h => outside ((H.mem_largeCopies_iff_of_incident lab a D hu inc).mp h)⟩
  · rintro ⟨inc,outside⟩
    exact ⟨inc,fun h => outside ((H.mem_largeCopies_iff_of_incident lab a D hu inc).mpr h)⟩

/-- Every copy of a large link joins an exceptional vertex to a vertex with a
label. -/
theorem largeCopies_hubs {e : F} (h : e ∈ H.largeCopies lab a D) :
    ∃ u i, lab u = none ∧ ∃ v, lab v = some i ∧ H.Joins u v e := by
  obtain ⟨u,i,hu,_,he⟩ := (H.mem_largeCopies lab a D).mp h
  exact ⟨u,i,hu,(H.mem_link_iff_joins lab).mp he⟩

/-- The copies of large links that join an exceptional vertex `u` to the
label `i` are, if there is one, the whole link `E(u,V_i)`, which is large:
"call a link large if its size is at least `8aΔ`" (TeX line 2064). -/
theorem largeCopies_filter_link {u : W} (hu : lab u = none) {i : Fin k} {e : F}
    (h : e ∈ H.largeCopies lab a D) (he : ∃ v, lab v = some i ∧ H.Joins u v e) :
    8 * a * D ≤ (((H.largeCopies lab a D).filter
      fun e => ∃ v, lab v = some i ∧ H.Joins u v e).card : ℝ) := by
  have inLink := (H.mem_link_iff_joins lab).mpr he
  obtain ⟨inc,tag⟩ := (H.mem_link lab).mp inLink
  obtain ⟨i',tag',large⟩ := (H.mem_largeCopies_iff_of_incident lab a D hu inc).mp h
  have same : i' = i := Option.some.inj (tag'.symm.trans tag)
  rw [same] at large
  have sub : H.link lab u i ⊆ (H.largeCopies lab a D).filter
      fun e => ∃ v, lab v = some i ∧ H.Joins u v e := by
    intro f hf
    exact mem_filter.mpr ⟨(H.mem_largeCopies lab a D).mpr ⟨u,i,hu,large,hf⟩,
      (H.mem_link_iff_joins lab).mp hf⟩
  have le : ((H.link lab u i).card : ℝ) ≤ (((H.largeCopies lab a D).filter
      fun e => ∃ v, lab v = some i ∧ H.Joins u v e).card : ℝ) := by
    exact_mod_cast card_le_card sub
  exact large.trans le

/-- The two ends of a copy in the detached graph. The end outside the
exceptional set of a copy of a large link is replaced by its private end. -/
noncomputable def detachmentEnds (e : F) :
    (W ⊕ ↥(H.largeCopies lab a D)) × (W ⊕ ↥(H.largeCopies lab a D)) :=
  if h : e ∈ H.largeCopies lab a D then
    (if lab (H.ends e).1 = none then (Sum.inl (H.ends e).1, Sum.inr ⟨e,h⟩)
      else (Sum.inr ⟨e,h⟩, Sum.inl (H.ends e).2))
  else (Sum.inl (H.ends e).1, Sum.inl (H.ends e).2)

theorem detachmentEnds_of_notMem {e : F} (h : e ∉ H.largeCopies lab a D) :
    H.detachmentEnds lab a D e = (Sum.inl (H.ends e).1, Sum.inl (H.ends e).2) := by
  unfold detachmentEnds
  rw [dite_eq_right h]

theorem detachmentEnds_of_first {e : F} (h : e ∈ H.largeCopies lab a D)
    (first : lab (H.ends e).1 = none) :
    H.detachmentEnds lab a D e = (Sum.inl (H.ends e).1, Sum.inr ⟨e,h⟩) := by
  unfold detachmentEnds
  rw [dite_eq_left h,ite_eq_left first]

theorem detachmentEnds_of_second {e : F} (h : e ∈ H.largeCopies lab a D)
    (first : lab (H.ends e).1 ≠ none) :
    H.detachmentEnds lab a D e = (Sum.inr ⟨e,h⟩, Sum.inl (H.ends e).2) := by
  unfold detachmentEnds
  rw [dite_eq_left h,ite_eq_right first]

/-- The original recipient of a private end; every other vertex is its own. -/
noncomputable def recipient : W ⊕ ↥(H.largeCopies lab a D) → W
  | Sum.inl v => v
  | Sum.inr p => if lab (H.ends p.val).1 = none then (H.ends p.val).2 else (H.ends p.val).1

theorem recipient_inl (v : W) : H.recipient lab a D (Sum.inl v) = v := rfl

theorem recipient_inr (p : ↥(H.largeCopies lab a D)) : H.recipient lab a D (Sum.inr p) =
    if lab (H.ends p.val).1 = none then (H.ends p.val).2 else (H.ends p.val).1 := rfl

/-- The recipients of the two ends of a copy in the detached graph are its
two old ends, in the same order. -/
theorem recipient_detachmentEnds (e : F) :
    H.recipient lab a D (H.detachmentEnds lab a D e).1 = (H.ends e).1 ∧
      H.recipient lab a D (H.detachmentEnds lab a D e).2 = (H.ends e).2 := by
  by_cases h : e ∈ H.largeCopies lab a D
  · by_cases first : lab (H.ends e).1 = none
    · rw [H.detachmentEnds_of_first lab a D h first]
      refine ⟨rfl,?_⟩
      change H.recipient lab a D (Sum.inr ⟨e,h⟩) = _
      rw [recipient_inr,ite_eq_left first]
    · rw [H.detachmentEnds_of_second lab a D h first]
      refine ⟨?_,rfl⟩
      change H.recipient lab a D (Sum.inr ⟨e,h⟩) = _
      rw [recipient_inr,ite_eq_right first]
  · rw [H.detachmentEnds_of_notMem lab a D h]
    exact ⟨rfl,rfl⟩

/-- The detached graph `J*` (TeX line 2073). It has the copies of the given
graph. Its vertices are the old vertices and the private ends, one for each
copy of a large link. -/
noncomputable def detached : Multigraph (W ⊕ ↥(H.largeCopies lab a D)) F where
  ends := H.detachmentEnds lab a D
  loopless e := by
    intro eq
    have r := H.recipient_detachmentEnds lab a D e
    rw [eq] at r
    exact H.loopless e (r.1.symm.trans r.2)

theorem detached_ends (e : F) :
    (H.detached lab a D).ends e = H.detachmentEnds lab a D e := rfl

/-- The label of a vertex of the detached graph is the label of its recipient:
"assign `x_e` label `i`" (TeX line 2068). -/
noncomputable def detachedLabel (w : W ⊕ ↥(H.largeCopies lab a D)) : Option (Fin k) :=
  lab (H.recipient lab a D w)

theorem detachedLabel_inl (v : W) : H.detachedLabel lab a D (Sum.inl v) = lab v := rfl

/-- The label of a private end is the label of the end of its copy outside
the exceptional set. -/
theorem detachedLabel_inr (p : ↥(H.largeCopies lab a D)) :
    H.detachedLabel lab a D (Sum.inr p) =
      if lab (H.ends p.val).1 = none then lab (H.ends p.val).2 else lab (H.ends p.val).1 := by
  change lab (H.recipient lab a D (Sum.inr p)) = _
  rw [recipient_inr]
  by_cases first : lab (H.ends p.val).1 = none
  · rw [ite_eq_left first,ite_eq_left first]
  · rw [ite_eq_right first,ite_eq_right first]

/-- "Its edges retain their labels from `J`" (TeX line 2074): each copy has the
same ends as before, up to the replacement of an end by a private end with
that recipient. -/
theorem detached_incident_recipient {w : W ⊕ ↥(H.largeCopies lab a D)} {e : F}
    (h : (H.detached lab a D).Incident w e) : H.Incident (H.recipient lab a D w) e := by
  have r := H.recipient_detachmentEnds lab a D e
  rcases h with h | h
  · left
    rw [h]
    exact r.1
  · right
    rw [h]
    exact r.2

/-- Every old incidence comes from an incidence of the detached graph. -/
theorem exists_detached_incident {v : W} {e : F} (h : H.Incident v e) :
    ∃ w, H.recipient lab a D w = v ∧ (H.detached lab a D).Incident w e := by
  have r := H.recipient_detachmentEnds lab a D e
  rcases h with h | h
  · exact ⟨(H.detachmentEnds lab a D e).1,r.1.trans h.symm,Or.inl rfl⟩
  · exact ⟨(H.detachmentEnds lab a D e).2,r.2.trans h.symm,Or.inr rfl⟩

/-- Two ends of one copy in the detached graph with the same recipient are equal. -/
theorem detached_eq_of_recipient {w w' : W ⊕ ↥(H.largeCopies lab a D)} {e : F}
    (h : (H.detached lab a D).Incident w e) (h' : (H.detached lab a D).Incident w' e)
    (same : H.recipient lab a D w = H.recipient lab a D w') : w = w' := by
  have r := H.recipient_detachmentEnds lab a D e
  rcases h with h | h <;> rcases h' with h' | h'
  · exact h.trans h'.symm
  · exfalso
    rw [h,h'] at same
    exact H.loopless e (r.1.symm.trans (same.trans r.2))
  · exfalso
    rw [h,h'] at same
    exact H.loopless e (r.1.symm.trans (same.symm.trans r.2))
  · exact h.trans h'.symm

/-- A private end meets exactly its own copy. -/
theorem detached_incident_inr {p : ↥(H.largeCopies lab a D)} {e : F} :
    (H.detached lab a D).Incident (Sum.inr p) e ↔ e = p.val := by
  constructor
  · intro h
    change Sum.inr p = (H.detachmentEnds lab a D e).1 ∨
      Sum.inr p = (H.detachmentEnds lab a D e).2 at h
    by_cases mem : e ∈ H.largeCopies lab a D
    · by_cases first : lab (H.ends e).1 = none
      · rw [H.detachmentEnds_of_first lab a D mem first] at h
        rcases h with h | h
        · exact absurd h Sum.inr_ne_inl
        · exact (congrArg Subtype.val (Sum.inr.inj h)).symm
      · rw [H.detachmentEnds_of_second lab a D mem first] at h
        rcases h with h | h
        · exact (congrArg Subtype.val (Sum.inr.inj h)).symm
        · exact absurd h Sum.inr_ne_inl
    · rw [H.detachmentEnds_of_notMem lab a D mem] at h
      rcases h with h | h
      · exact absurd h Sum.inr_ne_inl
      · exact absurd h Sum.inr_ne_inl
  · rintro rfl
    change Sum.inr p = (H.detachmentEnds lab a D p.val).1 ∨
      Sum.inr p = (H.detachmentEnds lab a D p.val).2
    by_cases first : lab (H.ends p.val).1 = none
    · rw [H.detachmentEnds_of_first lab a D p.property first]
      exact Or.inr rfl
    · rw [H.detachmentEnds_of_second lab a D p.property first]
      exact Or.inl rfl

/-- An old vertex keeps its copies, except the copies of large links at a
vertex outside the exceptional set. -/
theorem detached_incident_inl {v : W} {e : F} :
    (H.detached lab a D).Incident (Sum.inl v) e ↔
      H.Incident v e ∧ (e ∈ H.largeCopies lab a D → lab v = none) := by
  change (Sum.inl v = (H.detachmentEnds lab a D e).1 ∨
    Sum.inl v = (H.detachmentEnds lab a D e).2) ↔ _
  by_cases mem : e ∈ H.largeCopies lab a D
  · rcases H.largeCopies_ends lab a D mem with ⟨first,second⟩ | ⟨first,second⟩
    · rw [H.detachmentEnds_of_first lab a D mem first]
      constructor
      · rintro (h | h)
        · have eq : v = (H.ends e).1 := Sum.inl.inj h
          refine ⟨Or.inl eq,fun _ => ?_⟩
          rw [eq]
          exact first
        · exact absurd h Sum.inl_ne_inr
      · rintro ⟨inc,inU⟩
        rcases inc with h | h
        · exact Or.inl (congrArg Sum.inl h)
        · rw [h] at inU
          exact (second (inU mem)).elim
    · rw [H.detachmentEnds_of_second lab a D mem first]
      constructor
      · rintro (h | h)
        · exact absurd h Sum.inl_ne_inr
        · have eq : v = (H.ends e).2 := Sum.inl.inj h
          refine ⟨Or.inr eq,fun _ => ?_⟩
          rw [eq]
          exact second
      · rintro ⟨inc,inU⟩
        rcases inc with h | h
        · rw [h] at inU
          exact (first (inU mem)).elim
        · exact Or.inr (congrArg Sum.inl h)
  · rw [H.detachmentEnds_of_notMem lab a D mem]
    constructor
    · rintro (h | h)
      · exact ⟨Or.inl (Sum.inl.inj h),fun m => (mem m).elim⟩
      · exact ⟨Or.inr (Sum.inl.inj h),fun m => (mem m).elim⟩
    · rintro ⟨inc,_⟩
      rcases inc with h | h
      · exact Or.inl (congrArg Sum.inl h)
      · exact Or.inr (congrArg Sum.inl h)

/-- An exceptional vertex keeps all its copies. -/
theorem detached_incident_exceptional {u : W} (hu : lab u = none) {e : F} :
    (H.detached lab a D).Incident (Sum.inl u) e ↔ H.Incident u e :=
  (H.detached_incident_inl lab a D).trans (and_iff_left fun _ => hu)

theorem detached_incidentEdges {u : W} (hu : lab u = none) :
    (H.detached lab a D).incidentEdges (Sum.inl u) = H.incidentEdges u := by
  ext e
  rw [mem_incidentEdges,mem_incidentEdges]
  exact H.detached_incident_exceptional lab a D hu

/-- "A new degree-one vertex `x_e`" (TeX line 2068): a private end has degree one. -/
theorem detached_degree_inr (p : ↥(H.largeCopies lab a D)) :
    (H.detached lab a D).degree (Sum.inr p) = 1 := by
  have eq : (H.detached lab a D).incidentEdges (Sum.inr p) = {p.val} := by
    ext e
    rw [mem_incidentEdges,mem_singleton]
    exact H.detached_incident_inr lab a D
  change ((H.detached lab a D).incidentEdges (Sum.inr p)).card = 1
  rw [eq,card_singleton]

/-- The degrees of the old vertices do not grow. -/
theorem detached_degree_inl_le (v : W) :
    (H.detached lab a D).degree (Sum.inl v) ≤ H.degree v := by
  change ((H.detached lab a D).incidentEdges (Sum.inl v)).card ≤ (H.incidentEdges v).card
  apply card_le_card
  intro e he
  exact H.mem_incidentEdges.mpr
    ((H.detached_incident_inl lab a D).mp ((H.detached lab a D).mem_incidentEdges.mp he)).1

/-- An exceptional vertex keeps its degree. -/
theorem detached_degree_inl {u : W} (hu : lab u = none) :
    (H.detached lab a D).degree (Sum.inl u) = H.degree u := by
  change ((H.detached lab a D).incidentEdges (Sum.inl u)).card = (H.incidentEdges u).card
  rw [H.detached_incidentEdges lab a D hu]

/-- A private end is outside the exceptional set. -/
theorem detachedLabel_inr_ne_none (p : ↥(H.largeCopies lab a D)) :
    H.detachedLabel lab a D (Sum.inr p) ≠ none := by
  change lab (H.recipient lab a D (Sum.inr p)) ≠ none
  rw [recipient_inr]
  rcases H.largeCopies_ends lab a D p.property with ⟨first,second⟩ | ⟨first,second⟩
  · rw [ite_eq_left first]
    exact second
  · rw [ite_eq_right first]
    exact first

/-- The exceptional vertices of the detached graph are the old ones. -/
theorem detachedLabel_eq_none {w : W ⊕ ↥(H.largeCopies lab a D)} :
    H.detachedLabel lab a D w = none ↔ ∃ u, w = Sum.inl u ∧ lab u = none := by
  constructor
  · intro h
    cases w with
    | inl v => exact ⟨v,rfl,h⟩
    | inr p => exact (H.detachedLabel_inr_ne_none lab a D p h).elim
  · rintro ⟨u,rfl,hu⟩
    exact hu

/-- The recipient of the other end is the other end at the recipient. -/
theorem recipient_otherEnd {w : W ⊕ ↥(H.largeCopies lab a D)} {e : F}
    (h : (H.detached lab a D).Incident w e) :
    H.recipient lab a D ((H.detached lab a D).otherEnd w e) =
      H.otherEnd (H.recipient lab a D w) e := by
  have inc := H.detached_incident_recipient lab a D h
  have farInc := (H.detached lab a D).otherEnd_incident w e
  have far := H.detached_incident_recipient lab a D farInc
  rcases H.eq_or_eq_otherEnd inc far with eq | eq
  · exact ((H.detached lab a D).otherEnd_ne h
      (H.detached_eq_of_recipient lab a D farInc h eq)).elim
  · exact eq

/-- The other end of a copy at an exceptional vertex keeps its label. -/
theorem detached_otherEnd_label {u : W} (hu : lab u = none) {e : F} (inc : H.Incident u e) :
    H.detachedLabel lab a D ((H.detached lab a D).otherEnd (Sum.inl u) e) =
      lab (H.otherEnd u e) := by
  have key : H.recipient lab a D ((H.detached lab a D).otherEnd (Sum.inl u) e) =
      H.otherEnd u e :=
    H.recipient_otherEnd lab a D ((H.detached_incident_exceptional lab a D hu).mpr inc)
  change lab (H.recipient lab a D ((H.detached lab a D).otherEnd (Sum.inl u) e)) = _
  rw [key]

/-- The other end of a copy of a large link at an exceptional vertex is its private end. -/
theorem detached_otherEnd_private {u : W} (hu : lab u = none) {e : F} (inc : H.Incident u e)
    (h : e ∈ H.largeCopies lab a D) :
    (H.detached lab a D).otherEnd (Sum.inl u) e = Sum.inr ⟨e,h⟩ := by
  apply (H.detached lab a D).otherEnd_eq
    ((H.detached_incident_exceptional lab a D hu).mpr inc)
    ((H.detached_incident_inr lab a D).mpr rfl)
  exact Sum.inr_ne_inl

/-- "Record `v` as its original recipient" (TeX line 2069): the recipient of
the private end of a copy `e = uv` of a large link at `u` is the end `v`. -/
theorem private_end_recipient {u : W} (hu : lab u = none) {e : F} (inc : H.Incident u e)
    (h : e ∈ H.largeCopies lab a D) :
    H.recipient lab a D (Sum.inr ⟨e,h⟩) = H.otherEnd u e := by
  have key := H.recipient_otherEnd lab a D
    ((H.detached_incident_exceptional lab a D hu).mpr inc)
  rw [H.detached_otherEnd_private lab a D hu inc h] at key
  exact key

/-- "Assign `x_e` label `i`" (TeX line 2068): the private end of a copy of the
link `E(u,V_i)` has label `i`. -/
theorem private_end_label {u : W} (hu : lab u = none) {i : Fin k} {e : F}
    (he : e ∈ H.link lab u i) (h : e ∈ H.largeCopies lab a D) :
    H.detachedLabel lab a D (Sum.inr ⟨e,h⟩) = some i := by
  obtain ⟨inc,tag⟩ := (H.mem_link lab).mp he
  change lab (H.recipient lab a D (Sum.inr ⟨e,h⟩)) = some i
  rw [H.private_end_recipient lab a D hu inc h]
  exact tag

/-- The links at the exceptional vertices are those of the given graph:
"its edges retain their labels" (TeX line 2074). -/
theorem detached_link {u : W} (hu : lab u = none) (i : Fin k) :
    (H.detached lab a D).link (H.detachedLabel lab a D) (Sum.inl u) i = H.link lab u i := by
  unfold link
  rw [H.detached_incidentEdges lab a D hu]
  apply filter_congr
  intro e he
  rw [H.detached_otherEnd_label lab a D hu (H.mem_incidentEdges.mp he)]

theorem detached_exceptionalCopies {u : W} (hu : lab u = none) :
    (H.detached lab a D).exceptionalCopies (H.detachedLabel lab a D) (Sum.inl u) =
      H.exceptionalCopies lab u := by
  unfold exceptionalCopies
  rw [H.detached_incidentEdges lab a D hu]
  apply filter_congr
  intro e he
  rw [H.detached_otherEnd_label lab a D hu (H.mem_incidentEdges.mp he)]

theorem detached_linkWeight {u : W} (hu : lab u = none) (b : ℕ) (i : Fin k) :
    (H.detached lab a D).linkWeight (H.detachedLabel lab a D) b (Sum.inl u) i =
      H.linkWeight lab b u i := by
  unfold linkWeight
  rw [H.detached_link lab a D hu]

theorem detached_largeLink {u : W} (hu : lab u = none) (a' : ℝ) (b : ℕ) (i : Fin k) :
    (H.detached lab a D).LargeLink (H.detachedLabel lab a D) a' b (Sum.inl u) i ↔
      H.LargeLink lab a' b u i := by
  unfold LargeLink
  rw [H.detached_link lab a D hu]

theorem detached_outsideLarge {u : W} (hu : lab u = none) (a' : ℝ) (b : ℕ) :
    (H.detached lab a D).outsideLarge (H.detachedLabel lab a D) a' b (Sum.inl u) =
      H.outsideLarge lab a' b u := by
  unfold outsideLarge
  rw [H.detached_incidentEdges lab a D hu]
  apply filter_congr
  intro e he
  rw [H.detached_otherEnd_label lab a D hu (H.mem_incidentEdges.mp he)]
  simp only [H.detached_largeLink lab a D hu]

/-- The private ends of the detached graph have the property required of them. -/
theorem detached_privateEnds :
    (H.detached lab a D).PrivateEnds (H.detachedLabel lab a D) a D := by
  intro w i hw large e he
  obtain ⟨u,rfl,hu⟩ := (H.detachedLabel_eq_none lab a D).mp hw
  rw [H.detached_link lab a D hu] at he
  have inc := ((H.mem_link lab).mp he).1
  have mem : e ∈ H.largeCopies lab a D :=
    (H.mem_largeCopies lab a D).mpr
      ⟨u,i,hu,(H.detached_largeLink lab a D hu a D i).mp large,he⟩
  rw [H.detached_otherEnd_private lab a D hu inc mem]
  exact H.detached_degree_inr lab a D ⟨e,mem⟩

/-- "Each sampled perfect matching of `G` restricts to a matching in `J`, hence
gives a matching in `J*`" (TeX lines 2074–2076). -/
theorem detached_isMatching {M : Finset F} (h : H.IsMatching M) :
    (H.detached lab a D).IsMatching M := by
  intro w e f he hf ie incf
  exact h he hf (H.detached_incident_recipient lab a D ie)
    (H.detached_incident_recipient lab a D incf)

/-- A set of copies covers an exceptional vertex in the detached graph exactly
when it covers it in the given graph. -/
theorem detached_covers_exceptional {M : Finset F} {u : W} (hu : lab u = none) :
    (∃ e ∈ M, (H.detached lab a D).Incident (Sum.inl u) e) ↔ ∃ e ∈ M, H.Incident u e := by
  constructor
  · rintro ⟨e,he,inc⟩
    exact ⟨e,he,(H.detached_incident_exceptional lab a D hu).mp inc⟩
  · rintro ⟨e,he,inc⟩
    exact ⟨e,he,(H.detached_incident_exceptional lab a D hu).mpr inc⟩

section Sums

variable [Fintype W]

/-- "... a matching in `J*` with the same incidences at the labels `i`" (TeX
lines 2075–2076): a matching covers as many vertices with a given label in the
detached graph as in the given graph. -/
theorem detached_card_covered {M : Finset F} (h : H.IsMatching M) (i : Fin k) :
    (univ.filter fun w => H.detachedLabel lab a D w = some i ∧
      ∃ e ∈ M, (H.detached lab a D).Incident w e).card =
    (univ.filter fun v => lab v = some i ∧ ∃ e ∈ M, H.Incident v e).card := by
  apply card_bij (fun w _ => H.recipient lab a D w)
  · intro w hw
    obtain ⟨_,tag,e,he,inc⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_univ _,tag,e,he,H.detached_incident_recipient lab a D inc⟩
  · intro w hw w' hw' same
    obtain ⟨_,_,e,he,inc⟩ := mem_filter.mp hw
    obtain ⟨_,_,e',he',inc'⟩ := mem_filter.mp hw'
    have ie := H.detached_incident_recipient lab a D inc
    have ie' := H.detached_incident_recipient lab a D inc'
    rw [← same] at ie'
    have eq : e = e' := h he he' ie ie'
    rw [← eq] at inc'
    exact H.detached_eq_of_recipient lab a D inc inc' same
  · intro v hv
    obtain ⟨_,tag,e,he,inc⟩ := mem_filter.mp hv
    obtain ⟨w,rec,incw⟩ := H.exists_detached_incident lab a D inc
    refine ⟨w,mem_filter.mpr ⟨mem_univ _,?_,e,he,incw⟩,rec⟩
    change lab (H.recipient lab a D w) = some i
    rw [rec]
    exact tag

/-- The detachment preserves the sum of the degrees at every label: a private
end takes over one incidence of its recipient. -/
theorem detached_sum_degree (i : Fin k) :
    ∑ w ∈ univ.filter (fun w => H.detachedLabel lab a D w = some i),
        (H.detached lab a D).degree w =
      ∑ v ∈ univ.filter (fun v => lab v = some i), H.degree v := by
  rw [sum_degree_eq_sum_card,sum_degree_eq_sum_card]
  apply sum_congr rfl
  intro e _
  have single : H.IsMatching {e} := by
    intro v e₁ e₂ h₁ h₂ _ _
    rw [mem_singleton.mp h₁,mem_singleton.mp h₂]
  have h := H.detached_card_covered lab a D single i
  have left : ((univ.filter fun w => H.detachedLabel lab a D w = some i).filter
      fun w => (H.detached lab a D).Incident w e) =
      univ.filter fun w => H.detachedLabel lab a D w = some i ∧
        ∃ e' ∈ ({e} : Finset F), (H.detached lab a D).Incident w e' := by
    ext w
    simp only [mem_filter,mem_univ,true_and,mem_singleton,exists_eq_left]
  have right : ((univ.filter fun v => lab v = some i).filter fun v => H.Incident v e) =
      univ.filter fun v => lab v = some i ∧ ∃ e' ∈ ({e} : Finset F), H.Incident v e' := by
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_singleton,exists_eq_left]
  rw [left,right]
  exact h

/-- The exceptional set of the detached graph is the old exceptional set. -/
theorem detached_exceptional_eq :
    (univ.filter fun w => H.detachedLabel lab a D w = none) =
      (univ.filter fun u => lab u = none).map ⟨Sum.inl,Sum.inl_injective⟩ := by
  ext w
  rw [mem_filter,mem_map]
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨u,rfl,hu⟩ := (H.detachedLabel_eq_none lab a D).mp h
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨mem_univ _,(mem_filter.mp hu).2⟩

/-- A sum over the exceptional set of the detached graph is a sum over the
old exceptional set. -/
theorem detached_sum_exceptional (g : W ⊕ ↥(H.largeCopies lab a D) → ℝ) :
    ∑ w ∈ univ.filter (fun w => H.detachedLabel lab a D w = none), g w =
      ∑ u ∈ univ.filter (fun u => lab u = none), g (Sum.inl u) := by
  rw [H.detached_exceptional_eq lab a D,sum_map]
  rfl

theorem detached_card_exceptional :
    (univ.filter fun w => H.detachedLabel lab a D w = none).card =
      (univ.filter fun u => lab u = none).card := by
  rw [H.detached_exceptional_eq lab a D,card_map]

/-- The auxiliary graph `Q₀` of the detached graph is that of the given graph. -/
theorem detached_switchGraph (a' : ℝ) (b : ℕ) :
    (H.detached lab a D).switchGraph (H.detachedLabel lab a D) a' b =
      H.switchGraph lab a' b := by
  ext i j
  rw [switchGraph_adj,switchGraph_adj,H.detached_sum_exceptional lab a D]
  have same : ∀ u ∈ univ.filter (fun u => lab u = none),
      (H.detached lab a D).switchSurplus (H.detachedLabel lab a D) a' b i j (Sum.inl u) =
        H.switchSurplus lab a' b i j u := by
    intro u hu
    unfold switchSurplus
    rw [H.detached_linkWeight lab a D (mem_filter.mp hu).2,
      H.detached_linkWeight lab a D (mem_filter.mp hu).2]
  rw [sum_congr rfl same]

end Sums

end Multigraph

end Overfull.V64
