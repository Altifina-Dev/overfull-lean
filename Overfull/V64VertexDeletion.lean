import Overfull.V64TightContraction
import Mathlib.Data.Fin.Embedding
import Mathlib.Logic.Equiv.Fintype

/-! Coloring an even-order regular multigraph after deleting one vertex.
Fill the missing colors at the remaining vertices independently. In each
color the degree sum is even, so the restored vertex sees that color. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} (G : Overfull.V64.Multigraph V E) [Fintype E]

/-- Restrict both the vertices and the labeled edge copies. -/
noncomputable def inducedOn (X : Finset V) :
    Overfull.V64.Multigraph X (G.inducedEdges X) where
  ends e := (⟨(G.ends e.val).1, (G.mem_inducedEdges.mp e.property).1⟩,
    ⟨(G.ends e.val).2, (G.mem_inducedEdges.mp e.property).2⟩)
  loopless e h := G.loopless e.val (congrArg Subtype.val h)

theorem incident_inducedOn_iff {X : Finset V} (v : X) (e : G.inducedEdges X) :
    (G.inducedOn X).Incident v e ↔ G.Incident v.val e.val := by
  simp [Incident, inducedOn, Subtype.ext_iff]

noncomputable def vertexDeletion [Fintype V] (z : V) := G.inducedOn (univ.erase z)

private theorem proper_onEdges_of_inducedOn {X : Finset V} {d : ℕ}
    {c : G.inducedEdges X → Fin d} (hc : (G.inducedOn X).Proper c) :
    (G.onEdges (G.inducedEdges X)).Proper c := by
  intro v e f he hf same
  have ends := G.mem_inducedEdges.mp e.property
  have hv : v ∈ X := by
    rcases he with h | h <;> rw [h]
    · exact ends.1
    · exact ends.2
  exact hc ((G.incident_inducedOn_iff ⟨v,hv⟩ e).mpr he)
    ((G.incident_inducedOn_iff ⟨v,hv⟩ f).mpr hf) same

/-- Complete a partial injection on the incident labels to a complete palette. -/
private theorem palette_extension {d : ℕ} (degrees : ∀ v, G.degree v ≤ d)
    {F : Finset E} {c : F → Fin d} (hc : (G.onEdges F).Proper c) (v : V) :
    ∃ p : G.incidentEdges v ↪ Fin d, ∀ e : G.incidentEdges v, ∀ h : e.val ∈ F,
      p e = c ⟨e.val,h⟩ := by
  classical
  let base : G.incidentEdges v ↪ Fin d := (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (by simpa only [degree, Fintype.card_coe] using degrees v))
  let A := {e : G.incidentEdges v // e.val ∈ F}
  let input (e : A) := base e.val
  let output (e : A) := c ⟨e.val.val, e.property⟩
  have hi : Function.Injective input := fun _ _ h => Subtype.ext (base.injective h)
  have ho : Function.Injective output := by
    intro e f same
    have eq := @hc v ⟨e.val.val, e.property⟩ ⟨f.val.val, f.property⟩
      (G.mem_incidentEdges.mp e.val.property) (G.mem_incidentEdges.mp f.val.property) same
    exact Subtype.ext (Subtype.ext (congrArg (fun x : F => x.val) eq))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair input output hi ho
  exact ⟨base.trans σ.toEmbedding, fun e he => hσ ⟨e,he⟩⟩

/-- Once all other vertices see every color exactly once, parity forces
every color to appear at the last vertex of an even-order multigraph. -/
private theorem colors_at_last_vertex [Fintype V] {d : ℕ} (z : V) (even : Even G.order)
    (c : E → Fin d) (atOther : ∀ v, v ≠ z →
      Function.Bijective (fun e : G.incidentEdges v => c e.val)) :
    Function.Surjective (fun e : G.incidentEdges z => c e.val) := by
  classical
  intro i
  by_contra absent
  let F : Finset E := univ.filter fun e => c e = i
  let H := G.onEdges F
  have mono {e : F} : c e.val = i := (mem_filter.mp e.property).2
  have regularAway (v : V) (hv : v ≠ z) : H.degree v = 1 := by
    obtain ⟨e, he⟩ := (atOther v hv).surjective i
    let a : F := ⟨e.val, mem_filter.mpr ⟨mem_univ _, he⟩⟩
    have eq : H.incidentEdges v = {a} := by
      apply Finset.ext
      intro f
      constructor
      · intro hf
        have hf' : f.val ∈ G.incidentEdges v := G.mem_incidentEdges.mpr (H.mem_incidentEdges.mp hf)
        have same := (atOther v hv).injective (a₁ := ⟨f.val,hf'⟩) (a₂ := e)
          ((mono (e := f)).trans he.symm)
        exact mem_singleton.mpr (Subtype.ext (congrArg (fun x : G.incidentEdges v => x.val) same))
      · intro hf
        rw [mem_singleton.mp hf]
        exact H.mem_incidentEdges.mpr (G.mem_incidentEdges.mp e.property)
    simp [degree, eq]
  have degZero : H.degree z = 0 := by
    have empty : H.incidentEdges z = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have member := G.mem_incidentEdges.mpr (H.mem_incidentEdges.mp he)
      exact absent ⟨⟨e.val, member⟩, mono⟩
    simp [degree, empty]
  have total : ∑ v, H.degree v = (univ.erase z).card := by
    rw [← sum_erase_add (s := univ) (f := H.degree) (mem_univ z), degZero, add_zero]
    calc
      ∑ v ∈ univ.erase z, H.degree v = ∑ _v ∈ univ.erase z, 1 :=
        sum_congr rfl fun v hv => regularAway v (mem_erase.mp hv).1
      _ = _ := by simp
  have handshake := H.sum_degree
  rw [total, card_erase_of_mem (mem_univ z), card_univ] at handshake
  obtain ⟨s, hs⟩ := even
  change Fintype.card V = s + s at hs
  have positive : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨z⟩
  omega

omit [Fintype E] in
private theorem exists_other_end (z : V) (e : E) : ∃ v, v ≠ z ∧ G.Incident v e := by
  by_cases h : (G.ends e).1 = z
  · exact ⟨(G.ends e).2, fun eq => G.loopless e (h.trans eq.symm), Or.inr rfl⟩
  · exact ⟨(G.ends e).1, h, Or.inl rfl⟩

private theorem extend_away_from_vertex [Fintype V] {d : ℕ} (z : V)
    (degrees : ∀ v, G.degree v ≤ d)
    {c : G.inducedEdges (univ.erase z) → Fin d} (hc : (G.vertexDeletion z).Proper c) :
    ∃ C : E → Fin d, (∀ v, v ≠ z → Function.Injective (fun e : G.incidentEdges v => C e.val)) ∧
      ∀ e, C e.val = c e := by
  classical
  let F := G.inducedEdges (univ.erase z)
  have properOld : (G.onEdges F).Proper c := G.proper_onEdges_of_inducedOn hc
  choose palette keep using G.palette_extension degrees properOld
  choose other away hit using G.exists_other_end z
  have touches (e : E) (he : e ∉ F) : G.Incident z e := by
    by_contra h
    apply he
    exact G.mem_inducedEdges.mpr
      ⟨mem_erase.mpr ⟨fun eq => h (Or.inl eq.symm), mem_univ _⟩,
       mem_erase.mpr ⟨fun eq => h (Or.inr eq.symm), mem_univ _⟩⟩
  let C (e : E) := if h : e ∈ F then c ⟨e,h⟩ else
    palette (other e) ⟨e, G.mem_incidentEdges.mpr (hit e)⟩
  have paletteEq {u v : V} (eq : u = v) (e : E)
      (hu : e ∈ G.incidentEdges u) (hv : e ∈ G.incidentEdges v) :
      palette u ⟨e,hu⟩ = palette v ⟨e,hv⟩ := by
    subst v
    rfl
  have localEq (v : V) (hv : v ≠ z) (e : G.incidentEdges v) : C e.val = palette v e := by
    by_cases h : e.val ∈ F
    · simpa only [C, dite_eq_left h] using (keep v e h).symm
    · have h₁ := touches e.val h
      have h₂ := hit e.val
      have h₃ := G.mem_incidentEdges.mp e.property
      have h₄ := away e.val
      have eq : other e.val = v := by
        unfold Incident at h₁ h₂ h₃
        grind
      exact (dite_eq_right h).trans (paletteEq eq _ _ e.property)
  refine ⟨C, fun v hv => ?_, fun e => dite_eq_left e.property⟩
  have eq : (fun e : G.incidentEdges v => C e.val) = palette v := funext (localEq v hv)
  rw [eq]
  exact (palette v).injective

/-- Extend the given coloring while preserving every surviving edge's color. -/
theorem extends_vertexDeletionColoring [Fintype V] {d : ℕ} (z : V)
    (reg : G.Regular d) (even : Even G.order)
    {c : G.inducedEdges (univ.erase z) → Fin d} (hc : (G.vertexDeletion z).Proper c) :
    ∃ C : E → Fin d, G.Proper C ∧ ∀ e, C e.val = c e := by
  classical
  obtain ⟨C, away, keep⟩ := G.extend_away_from_vertex z (fun v => (reg v).le) hc
  have atOther (v : V) (hv : v ≠ z) : Function.Bijective
      (fun e : G.incidentEdges v => C e.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨away v hv, by
      simpa only [degree, Fintype.card_coe, Fintype.card_fin] using reg v⟩
  have atZ := (Fintype.bijective_iff_surjective_and_card
    (fun e : G.incidentEdges z => C e.val)).mpr
      ⟨G.colors_at_last_vertex z even C atOther, by
        simpa only [degree, Fintype.card_coe, Fintype.card_fin] using reg z⟩
  refine ⟨C, ?_, keep⟩
  intro v e f he hf same
  have inject : Function.Injective (fun e : G.incidentEdges v => C e.val) := by
    by_cases eq : v = z
    · subst v
      exact atZ.injective
    · exact (atOther v eq).injective
  exact congrArg Subtype.val (@inject ⟨e, G.mem_incidentEdges.mpr he⟩
    ⟨f, G.mem_incidentEdges.mpr hf⟩ same)

theorem colorable_of_vertexDeletion [Fintype V] {d : ℕ} (z : V) (reg : G.Regular d)
    (even : Even G.order) (h : (G.vertexDeletion z).Colorable d) : G.Colorable d := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨C, proper, _⟩ := G.extends_vertexDeletionColoring z reg even hc
  exact ⟨C, proper⟩

private theorem incident_of_covered {d : ℕ} {c : E → Fin d} {X : Finset V} {i : Fin d}
    {v : V} (hv : v ∈ G.coveredVertices c X i) :
    ∃ e, e ∈ G.colorClassEdges c X i ∧ G.Incident v e := by
  classical
  obtain ⟨e, he, ve⟩ := mem_biUnion.mp hv
  exact ⟨e, he, G.mem_endVertices.mp ve⟩

private theorem eq_of_uncovered {d : ℕ} {c : E → Fin d} (hc : G.Proper c)
    {X : Finset V} (tight : G.Tight d X) (i : Fin d) {u v : V} (hu : u ∈ X) (hv : v ∈ X)
    (uMiss : u ∉ G.coveredVertices c X i) (vMiss : v ∉ G.coveredVertices c X i) : u = v := by
  classical
  exact card_le_one_iff.mp (G.card_uncovered_of_tight hc tight i).le
    (mem_sdiff.mpr ⟨hu,uMiss⟩) (mem_sdiff.mpr ⟨hv,vMiss⟩)

/-- Lemma 8.1. On the odd-order deletion, the edge count forces each color
to miss exactly one vertex. A restored copy can take this color only there. -/
theorem extends_vertexDeletionColoring_of_count [Fintype V] {d : ℕ} (z : V)
    (degrees : ∀ v, G.degree v ≤ d) (even : Even G.order)
    (count : G.inducedEdgeCount (univ.erase z) = d * ((G.order - 2) / 2))
    {c : G.inducedEdges (univ.erase z) → Fin d} (hc : (G.vertexDeletion z).Proper c) :
    ∃ C : E → Fin d, G.Proper C ∧ ∀ e, C e.val = c e := by
  classical
  let X := (univ : Finset V).erase z
  let H := G.vertexDeletion z
  obtain ⟨C, away, keep⟩ := G.extend_away_from_vertex z degrees hc
  have size : (univ : Finset X).card = G.order - 1 := by
    simp [X, order]
  obtain ⟨s, hs⟩ := even
  have pos : 0 < G.order := Fintype.card_pos_iff.mpr ⟨z⟩
  have tight : H.Tight d univ := by
    constructor
    · refine ⟨s-1, ?_⟩
      rw [size]
      omega
    · have interior : H.inducedEdgeCount univ = G.inducedEdgeCount X := by
        rw [H.inducedEdgeCount_univ]
        exact Fintype.card_coe _
      rw [interior, count, size]
      calc
        2 * (d * ((G.order - 2) / 2)) = d * (2 * ((G.order - 2) / 2)) := by ac_rfl
        _ = d * (G.order - 1 - 1) := by
          congr 1
          omega
  have uncovered (u : X) (e : E) (ze : G.Incident z e) (ue : G.Incident u.val e) :
      u ∉ H.coveredVertices c univ (C e) := by
    intro covered
    obtain ⟨f, hf, uf⟩ := H.incident_of_covered covered
    have same := (H.mem_colorClassEdges.mp hf).2
    have inc := (G.incident_inducedOn_iff u f).mp uf
    have inject := away u.val (mem_erase.mp u.property).1
    have eq := @inject
      ⟨f.val, G.mem_incidentEdges.mpr inc⟩ ⟨e, G.mem_incidentEdges.mpr ue⟩
      ((keep f).trans same)
    have equal : f.val = e := congrArg (fun a : G.incidentEdges u.val => a.val) eq
    have inside := G.mem_inducedEdges.mp f.property
    have zf : G.Incident z f.val := equal.symm ▸ ze
    rcases zf with hz | hz
    · exact (mem_erase.mp inside.1).1 hz.symm
    · exact (mem_erase.mp inside.2).1 hz.symm
  refine ⟨C, ?_, keep⟩
  intro v e f he hf same
  by_cases vz : v = z
  · subst v
    obtain ⟨u, hu, ue⟩ := G.exists_other_end z e
    obtain ⟨w, hw, wf⟩ := G.exists_other_end z f
    let a : X := ⟨u, mem_erase.mpr ⟨hu, mem_univ _⟩⟩
    let b : X := ⟨w, mem_erase.mpr ⟨hw, mem_univ _⟩⟩
    have left := uncovered a e he ue
    have right := uncovered b f hf wf
    rw [← same] at right
    have eq := H.eq_of_uncovered hc tight (C e) (mem_univ _) (mem_univ _) left right
    have uw : u = w := congrArg (fun a : X => a.val) eq
    subst w
    have inject := away u hu
    exact congrArg (fun t : G.incidentEdges u => t.val)
      (@inject ⟨e, G.mem_incidentEdges.mpr ue⟩ ⟨f, G.mem_incidentEdges.mpr wf⟩ same)
  · have inject := away v vz
    exact congrArg (fun t : G.incidentEdges v => t.val)
      (@inject ⟨e, G.mem_incidentEdges.mpr he⟩ ⟨f, G.mem_incidentEdges.mpr hf⟩ same)

end Overfull.V64.Multigraph
