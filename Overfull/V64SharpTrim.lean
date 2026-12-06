import Overfull.V64SharpDeletionCounts

/-! Remove a prescribed set of edge copies. If they all lie in one
bundle, both endpoint deletions retain their entire original subgraph. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype E] (G : Overfull.V64.Multigraph V E) (D : Finset E)

noncomputable def removeCopies := G.onEdges (univ \ D)

theorem degree_removeCopies (x : V) :
    (G.removeCopies D).degree x = ((G.incidentEdges x) \ D).card := by
  classical
  apply card_bij (fun (e : ↥((univ : Finset E) \ D)) _ => e.val)
  · intro e he
    exact mem_sdiff.mpr ⟨G.mem_incidentEdges.mpr ((G.removeCopies D).mem_incidentEdges.mp he),
      (mem_sdiff.mp e.property).2⟩
  · exact fun _ _ _ _ eq => Subtype.ext eq
  · intro e he
    let f : ↥((univ : Finset E) \ D) := ⟨e,mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp he).2⟩⟩
    exact ⟨f,(G.removeCopies D).mem_incidentEdges.mpr (G.mem_incidentEdges.mp (mem_sdiff.mp he).1),rfl⟩

theorem multiplicity_removeCopies (x y : V) :
    (G.removeCopies D).multiplicity x y = ((G.parallelEdges x y) \ D).card := by
  classical
  apply card_bij (fun (e : ↥((univ : Finset E) \ D)) _ => e.val)
  · intro e he
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩,(mem_sdiff.mp e.property).2⟩
  · exact fun _ _ _ _ eq => Subtype.ext eq
  · intro e he
    let f : ↥((univ : Finset E) \ D) := ⟨e,mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp he).2⟩⟩
    exact ⟨f,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_sdiff.mp he).1).2⟩,rfl⟩

theorem colorable_removeCopies {d : ℕ} (hc : G.Colorable d) : (G.removeCopies D).Colorable d := by
  obtain ⟨c,proper⟩ := hc
  refine ⟨fun e => c e.val, ?_⟩
  intro v e f he hf same
  exact Subtype.ext (proper he hf same)

theorem matchingCover_removeCopies {t d : ℕ} (cover : G.MatchingCover t d) :
    (G.removeCopies D).MatchingCover t d := by
  classical
  obtain ⟨M,matching,occurs⟩ := cover
  let restricted (j : Fin d) : Finset ↥((univ : Finset E) \ D) := univ.filter (fun f => f.val ∈ M j)
  have mem (j : Fin d) (f : ↥((univ : Finset E) \ D)) :
      f ∈ restricted j ↔ f.val ∈ M j := by simp [restricted]
  refine ⟨restricted, ?_, ?_⟩
  · intro j v e f he hf incE incF
    exact Subtype.ext (matching j ((mem _ _).mp he) ((mem _ _).mp hf) incE incF)
  · intro e
    simpa only [mem] using occurs e.val

theorem colorable_deleted_of_removeCopies [Fintype V] {d : ℕ} (z : V)
    (atZ : ∀ e ∈ D, G.Incident z e) (hc : (G.removeCopies D).Colorable d) :
    (G.vertexDeletion z).Colorable d := by
  classical
  let X := (univ : Finset V).erase z
  have inSet (e : G.inducedEdges X) : e.val ∉ D := by
    intro he
    have inside := G.mem_inducedEdges.mp e.property
    rcases atZ _ he with eq | eq
    · exact (mem_erase.mp inside.1).1 eq.symm
    · exact (mem_erase.mp inside.2).1 eq.symm
  let incl (e : G.inducedEdges X) : ↥((univ : Finset E) \ D) := ⟨e.val,mem_sdiff.mpr ⟨mem_univ _,inSet e⟩⟩
  obtain ⟨c,proper⟩ := hc
  refine ⟨c ∘ incl, ?_⟩
  intro v e f he hf same
  have meetE : (G.removeCopies D).Incident v.val (incl e) := (G.incident_inducedOn_iff v e).mp he
  have meetF : (G.removeCopies D).Incident v.val (incl f) := (G.incident_inducedOn_iff v f).mp hf
  exact Subtype.ext (congrArg (fun a : ↥((univ : Finset E) \ D) => a.val) (proper meetE meetF same))

end Overfull.V64.Multigraph
