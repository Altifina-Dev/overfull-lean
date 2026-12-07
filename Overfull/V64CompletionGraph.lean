import Overfull.V64CompletionStatement
import Overfull.V64SmallShoreDeficiency
import Overfull.V64EdgesBetween

/-! The graph `H` of Lemma 7.2 for a given distribution of the missing
incidences. Its vertices are the old vertices and the new ones. Its copies
are the copies of `L`, the ordinary copies between new vertices, and one
copy from each old vertex to a new vertex for each missing incidence. This
file records the degrees of `H`, which do not depend on how the
distribution was found. -/

namespace Overfull.V64

open Finset
open scoped Classical

/-- The missing incidences of a multigraph with degrees at most `D`:
`D - d(v)` of them at each vertex `v`. -/
abbrev Missing {V E : Type} [Fintype E] (L : Multigraph V E) (D : ℕ) :=
  Σ v : V, Fin (D - L.degree v)

variable {V E W O : Type} [Fintype E] (L : Multigraph V E) (D : ℕ)
  (att : Missing L D → W) (ord : O → W × W) (distinct : ∀ o, (ord o).1 ≠ (ord o).2)

/-- The completion: the copies of `L`, the ordinary copies with both ends
new, and for each missing incidence a copy from its old vertex to the new
vertex that received it. -/
def completion : Multigraph (V ⊕ W) (E ⊕ O ⊕ Missing L D) where
  ends x := match x with
    | .inl e => (.inl (L.ends e).1,.inl (L.ends e).2)
    | .inr (.inl o) => (.inr (ord o).1,.inr (ord o).2)
    | .inr (.inr ms) => (.inl ms.1,.inr (att ms))
  loopless := by
    rintro (e | o | ms)
    · exact fun h => L.loopless e (Sum.inl.inj h)
    · exact fun h => distinct o (Sum.inr.inj h)
    · exact Sum.inl_ne_inr

/-- The copies of `L` among the copies of the completion. -/
def oldCopy (L : Multigraph V E) (D : ℕ) (O : Type) : E ↪ E ⊕ O ⊕ Missing L D :=
  ⟨Sum.inl,Sum.inl_injective⟩

/-- The ordinary copies among the copies of the completion. -/
def ordCopy (L : Multigraph V E) (D : ℕ) (O : Type) : O ↪ E ⊕ O ⊕ Missing L D :=
  ⟨fun o => Sum.inr (Sum.inl o),fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩

/-- The copies of the missing incidences among the copies of the completion. -/
def missingCopy (L : Multigraph V E) (D : ℕ) (O : Type) :
    Missing L D ↪ E ⊕ O ⊕ Missing L D :=
  ⟨fun ms => Sum.inr (Sum.inr ms),fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩

section Incidence

theorem completion_incident_old_old (v : V) (e : E) :
    (completion L D att ord distinct).Incident (.inl v) (.inl e) ↔ L.Incident v e := by
  simp [Multigraph.Incident,completion]

theorem completion_incident_old_ord (v : V) (o : O) :
    ¬ (completion L D att ord distinct).Incident (.inl v) (.inr (.inl o)) := by
  simp [Multigraph.Incident,completion]

theorem completion_incident_old_missing (v : V) (ms : Missing L D) :
    (completion L D att ord distinct).Incident (.inl v) (.inr (.inr ms)) ↔ v = ms.1 := by
  simp [Multigraph.Incident,completion]

theorem completion_incident_new_old (w : W) (e : E) :
    ¬ (completion L D att ord distinct).Incident (.inr w) (.inl e) := by
  simp [Multigraph.Incident,completion]

theorem completion_incident_new_ord (w : W) (o : O) :
    (completion L D att ord distinct).Incident (.inr w) (.inr (.inl o)) ↔
      w = (ord o).1 ∨ w = (ord o).2 := by
  simp [Multigraph.Incident,completion]

theorem completion_incident_new_missing (w : W) (ms : Missing L D) :
    (completion L D att ord distinct).Incident (.inr w) (.inr (.inr ms)) ↔ w = att ms := by
  simp [Multigraph.Incident,completion]

end Incidence

variable [Fintype V]

/-- The missing incidences at one vertex. -/
theorem card_missing_at (v : V) :
    (univ.filter fun ms : Missing L D => ms.1 = v).card = D - L.degree v := by
  have eq : (univ.filter fun ms : Missing L D => ms.1 = v) =
      (univ : Finset (Fin (D - L.degree v))).map
        ⟨fun j : Fin (D - L.degree v) => (⟨v,j⟩ : Missing L D),fun a b h => by
          cases h
          rfl⟩ := by
    ext ⟨u,j⟩
    rw [mem_filter,mem_map]
    constructor
    · rintro ⟨_,h⟩
      have same : u = v := h
      subst same
      exact ⟨j,mem_univ _,rfl⟩
    · rintro ⟨j',_,h⟩
      have same : v = u := congrArg Sigma.fst h
      exact ⟨mem_univ _,same.symm⟩
  rw [eq,card_map,card_univ,Fintype.card_fin]

variable [Fintype O]

/-- Every old vertex of degree at most `D` in `L` has degree `D` in `H`. -/
theorem completion_degree_old (v : V) (hv : L.degree v ≤ D) :
    (completion L D att ord distinct).degree (.inl v) = D := by
  have eq : (completion L D att ord distinct).incidentEdges (.inl v) =
      (L.incidentEdges v).map (oldCopy L D O) ∪
        (univ.filter fun ms : Missing L D => ms.1 = v).map (missingCopy L D O) := by
    ext x
    rw [Multigraph.mem_incidentEdges,mem_union,mem_map,mem_map]
    rcases x with e | o | ms
    · rw [completion_incident_old_old]
      constructor
      · intro h
        exact Or.inl ⟨e,L.mem_incidentEdges.mpr h,rfl⟩
      · rintro (⟨e',he',eq⟩ | ⟨ms,_,eq⟩)
        · have same : e' = e := Sum.inl.inj eq
          rw [← same]
          exact L.mem_incidentEdges.mp he'
        · exact (Sum.inr_ne_inl eq).elim
    · constructor
      · intro h
        exact (completion_incident_old_ord L D att ord distinct v o h).elim
      · rintro (⟨e',_,eq⟩ | ⟨ms,_,eq⟩)
        · exact (Sum.inl_ne_inr eq).elim
        · exact (Sum.inr_ne_inl (Sum.inr.inj eq)).elim
    · rw [completion_incident_old_missing]
      constructor
      · intro h
        exact Or.inr ⟨ms,mem_filter.mpr ⟨mem_univ _,h.symm⟩,rfl⟩
      · rintro (⟨e',_,eq⟩ | ⟨ms',hms,eq⟩)
        · exact (Sum.inl_ne_inr eq).elim
        · have same : ms' = ms := Sum.inr.inj (Sum.inr.inj eq)
          rw [← same]
          exact ((mem_filter.mp hms).2).symm
  have dis : Disjoint ((L.incidentEdges v).map (oldCopy L D O))
      ((univ.filter fun ms : Missing L D => ms.1 = v).map (missingCopy L D O)) := by
    rw [disjoint_left]
    intro x h1 h2
    obtain ⟨e,_,rfl⟩ := mem_map.mp h1
    obtain ⟨ms,_,eq⟩ := mem_map.mp h2
    exact Sum.inr_ne_inl eq
  change ((completion L D att ord distinct).incidentEdges (.inl v)).card = D
  rw [eq,card_union_of_disjoint dis,card_map,card_map,card_missing_at]
  change L.degree v + (D - L.degree v) = D
  omega

/-- The degree of a new vertex: the ends of ordinary copies and the missing
incidences that it received. -/
theorem completion_degree_new (w : W) :
    (completion L D att ord distinct).degree (.inr w) =
      (univ.filter fun o : O => (ord o).1 = w).card +
        (univ.filter fun o : O => (ord o).2 = w).card +
        (univ.filter fun ms : Missing L D => att ms = w).card := by
  have eq : (completion L D att ord distinct).incidentEdges (.inr w) =
      ((univ.filter fun o : O => (ord o).1 = w) ∪
        (univ.filter fun o : O => (ord o).2 = w)).map (ordCopy L D O) ∪
        (univ.filter fun ms : Missing L D => att ms = w).map (missingCopy L D O) := by
    ext x
    rw [Multigraph.mem_incidentEdges,mem_union,mem_map,mem_map]
    rcases x with e | o | ms
    · constructor
      · intro h
        exact (completion_incident_new_old L D att ord distinct w e h).elim
      · rintro (⟨o,_,eq⟩ | ⟨ms,_,eq⟩)
        · exact (Sum.inr_ne_inl eq).elim
        · exact (Sum.inr_ne_inl eq).elim
    · rw [completion_incident_new_ord]
      constructor
      · intro h
        refine Or.inl ⟨o,mem_union.mpr ?_,rfl⟩
        rcases h with h | h
        · exact Or.inl (mem_filter.mpr ⟨mem_univ _,h.symm⟩)
        · exact Or.inr (mem_filter.mpr ⟨mem_univ _,h.symm⟩)
      · rintro (⟨o',ho',eq⟩ | ⟨ms,_,eq⟩)
        · have same : o' = o := Sum.inl.inj (Sum.inr.inj eq)
          rw [← same]
          rcases mem_union.mp ho' with h | h
          · exact Or.inl ((mem_filter.mp h).2).symm
          · exact Or.inr ((mem_filter.mp h).2).symm
        · exact (Sum.inr_ne_inl (Sum.inr.inj eq)).elim
    · rw [completion_incident_new_missing]
      constructor
      · intro h
        exact Or.inr ⟨ms,mem_filter.mpr ⟨mem_univ _,h.symm⟩,rfl⟩
      · rintro (⟨o,_,eq⟩ | ⟨ms',hms,eq⟩)
        · exact (Sum.inl_ne_inr (Sum.inr.inj eq)).elim
        · have same : ms' = ms := Sum.inr.inj (Sum.inr.inj eq)
          rw [← same]
          exact ((mem_filter.mp hms).2).symm
  have dis1 : Disjoint (univ.filter fun o : O => (ord o).1 = w)
      (univ.filter fun o : O => (ord o).2 = w) := by
    rw [disjoint_left]
    intro o h1 h2
    exact distinct o (((mem_filter.mp h1).2).trans ((mem_filter.mp h2).2).symm)
  have dis2 : Disjoint
      (((univ.filter fun o : O => (ord o).1 = w) ∪
        (univ.filter fun o : O => (ord o).2 = w)).map (ordCopy L D O))
      ((univ.filter fun ms : Missing L D => att ms = w).map (missingCopy L D O)) := by
    rw [disjoint_left]
    intro x h1 h2
    obtain ⟨o,_,rfl⟩ := mem_map.mp h1
    obtain ⟨ms,_,eq⟩ := mem_map.mp h2
    exact Sum.inr_ne_inl (Sum.inr.inj eq)
  change ((completion L D att ord distinct).incidentEdges (.inr w)).card = _
  rw [eq,card_union_of_disjoint dis2,card_map,card_map,card_union_of_disjoint dis1]

end Overfull.V64
