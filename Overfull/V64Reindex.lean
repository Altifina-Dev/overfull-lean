import Overfull.V64Obstructions

/-! Transport of edge-labeled multigraphs along independent bijections of vertices and labels. -/

namespace Overfull.V64.Multigraph

open Finset

variable {V E W F : Type*} (G : Multigraph V E) (i : V ≃ W) (j : E ≃ F)

def reindex : Multigraph W F where
  ends f := (i (G.ends (j.symm f)).1, i (G.ends (j.symm f)).2)
  loopless f := fun eq => G.loopless (j.symm f) (i.injective eq)

@[simp] theorem reindex_incident (x : V) (e : E) :
    (G.reindex i j).Incident (i x) (j e) ↔ G.Incident x e := by
  simp [Incident, reindex]

@[simp] theorem reindex_joins (x y : V) (e : E) :
    (G.reindex i j).Joins (i x) (i y) (j e) ↔ G.Joins x y e := by
  simp [Joins, reindex, Prod.ext_iff]

variable [Fintype E] [Fintype F]

@[simp] theorem reindex_degree (x : V) : (G.reindex i j).degree (i x) = G.degree x := by
  classical
  have eq : (G.reindex i j).incidentEdges (i x) = (G.incidentEdges x).map j.toEmbedding := by
    ext f
    obtain ⟨e, rfl⟩ := j.surjective f
    simp
  simp [degree, eq]

@[simp] theorem reindex_multiplicity (x y : V) :
    (G.reindex i j).multiplicity (i x) (i y) = G.multiplicity x y := by
  classical
  have eq : (G.reindex i j).parallelEdges (i x) (i y) =
      (G.parallelEdges x y).map j.toEmbedding := by
    ext f
    obtain ⟨e, rfl⟩ := j.surjective f
    simp [parallelEdges]
  simp [multiplicity, eq]

@[simp] theorem reindex_inducedEdgeCount (X : Finset V) :
    (G.reindex i j).inducedEdgeCount (X.map i.toEmbedding) = G.inducedEdgeCount X := by
  classical
  have eq : (G.reindex i j).inducedEdges (X.map i.toEmbedding) =
      (G.inducedEdges X).map j.toEmbedding := by
    ext f
    obtain ⟨e, rfl⟩ := j.surjective f
    simp [reindex]
  simp [inducedEdgeCount, eq]

theorem reindex_feasible {D : ℕ} (h : G.Feasible D) : (G.reindex i j).Feasible D := by
  classical
  constructor
  · intro y
    obtain ⟨x, rfl⟩ := i.surjective y
    simpa using h.1 x
  · intro Y odd
    let X := Y.map i.symm.toEmbedding
    have eq : X.map i.toEmbedding = Y := by ext y; simp [X]
    rw [← eq, G.reindex_inducedEdgeCount, card_map]
    exact h.2 X (by simpa [X] using odd)

theorem reindex_cap {r : ℕ} (h : G.MultiplicityLE r) : (G.reindex i j).MultiplicityLE r := by
  rintro x y
  obtain ⟨x, rfl⟩ := i.surjective x
  obtain ⟨y, rfl⟩ := i.surjective y
  simpa using h x y

omit [Fintype E] [Fintype F] in
theorem reindex_colorable {D : ℕ} : (G.reindex i j).Colorable D ↔ G.Colorable D := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun e => c (j e), ?_⟩
    intro x e f he hf same
    exact j.injective (hc ((G.reindex_incident i j x e).2 he)
      ((G.reindex_incident i j x f).2 hf) same)
  · rintro ⟨c, hc⟩
    refine ⟨fun f => c (j.symm f), ?_⟩
    rintro y f g hf hg same
    obtain ⟨x, rfl⟩ := i.surjective y
    obtain ⟨e, rfl⟩ := j.surjective f
    obtain ⟨a, rfl⟩ := j.surjective g
    apply congrArg j
    exact hc ((G.reindex_incident i j x e).1 hf) ((G.reindex_incident i j x a).1 hg)
      (by simpa using same)

theorem reindex_chromaticIndex : (G.reindex i j).chromaticIndex = G.chromaticIndex :=
  le_antisymm ((G.reindex i j).chromaticIndex_le_of_colorable
     ((G.reindex_colorable i j).2 G.colorable_chromaticIndex))
    (G.chromaticIndex_le_of_colorable ((G.reindex_colorable i j).1
      (G.reindex i j).colorable_chromaticIndex))

theorem reindex_deficiency [Fintype V] [Fintype W] (D : ℕ) :
    (G.reindex i j).deficiency D = G.deficiency D := by
  unfold deficiency
  rw [← i.sum_comp (fun y => D - (G.reindex i j).degree y)]
  simp

end Overfull.V64.Multigraph
