import Overfull.V64ContractionCounts
import Overfull.V64VertexDeletion

/-! A coloring of a tight odd interior pairs every boundary edge with
a distinct internal color missing at its endpoint. The vertex palettes
record compatible colors for every incident edge. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} (G : Overfull.V64.Multigraph V E) [Fintype E] (X : Finset V)

structure BoundaryPairing (d : ℕ) where
  inside : G.inducedEdges X → Fin d
  boundary : G.boundaryEdges X ↪ Fin d
  palette : (v : X) → G.incidentEdges v.val ↪ Fin d
  interiorAgreement : ∀ (v : X) (e : G.inducedEdges X) (h : G.Incident v.val e.val),
    palette v ⟨e.val,G.mem_incidentEdges.mpr h⟩ = inside e
  boundaryAgreement : ∀ (v : X) (e : G.boundaryEdges X) (h : G.Incident v.val e.val),
    palette v ⟨e.val,G.mem_incidentEdges.mpr h⟩ = boundary e

private theorem unique_boundary_end (e : G.boundaryEdges X) (u v : X)
    (hu : G.Incident u.val e.val) (hv : G.Incident v.val e.val) : u = v := by
  have outside := (mem_filter.mp e.property).2.2
  rw [mem_inducedEdges] at outside
  have ux := u.property
  have vx := v.property
  apply Subtype.ext
  unfold Incident at hu hv
  grind

theorem exists_boundaryPairing {d : ℕ} (hG : G.Feasible d) (tight : G.Tight d X)
    (hX : (G.inducedOn X).Colorable d) : Nonempty (G.BoundaryPairing X d) := by
  obtain ⟨c,hc⟩ := hX
  let H := G.onEdges (G.inducedEdges X)
  have proper : H.Proper c := G.proper_onEdges_of_inducedOn hc
  have tightH : H.Tight d X := by
    have all : H.inducedEdges X = univ := eq_univ_iff_forall.mpr fun e =>
      H.mem_inducedEdges.mpr (G.mem_inducedEdges.mp e.property)
    refine ⟨tight.1,?_⟩
    simpa only [inducedEdgeCount, all, card_univ, Fintype.card_coe] using tight.2
  choose p keep using G.palette_extension hG.1 proper
  obtain ⟨u,meets⟩ : ∃ u : (e : G.boundaryEdges X) → X, ∀ e, G.Incident (u e).val e.val := by
    have each (e : G.boundaryEdges X) : ∃ z : X, G.Incident z.val e.val := by
      obtain ⟨v,hv,inc⟩ := (mem_filter.mp e.property).2.1
      exact ⟨⟨v,hv⟩,inc⟩
    exact Classical.axiomOfChoice each
  let b (e : G.boundaryEdges X) := p (u e).val ⟨e.val,G.mem_incidentEdges.mpr (meets e)⟩
  have agree (v : X) (e : G.boundaryEdges X) (h : G.Incident v.val e.val) :
      p v.val ⟨e.val,G.mem_incidentEdges.mpr h⟩ = b e := by
    obtain rfl := G.unique_boundary_end X e v (u e) h (meets e)
    rfl
  have misses (e : G.boundaryEdges X) : (u e).val ∉ H.coveredVertices c X (b e) := by
    intro covered
    obtain ⟨f,hf,atEnd⟩ := mem_biUnion.mp covered
    have same := (H.mem_colorClassEdges.mp hf).2
    have inc : G.Incident (u e).val f.val := H.mem_endVertices.mp atEnd
    let f' : G.incidentEdges (u e).val := ⟨f.val,G.mem_incidentEdges.mpr inc⟩
    have eq := (p (u e).val).injective ((keep _ f' f.property).trans same)
    have equal : f.val = e.val := congrArg Subtype.val eq
    exact (mem_filter.mp e.property).2.2 (equal ▸ f.property)
  have inj : Function.Injective b := by
    intro e f eq
    have missF := misses f
    rw [← eq] at missF
    have atSame : u e = u f := Subtype.ext (card_le_one_iff.mp
      (H.card_uncovered_of_tight proper tightH (b e)).le
      (mem_sdiff.mpr ⟨(u e).property,misses e⟩) (mem_sdiff.mpr ⟨(u f).property,missF⟩))
    have touches : G.Incident (u e).val f.val := atSame ▸ meets f
    have colors := (agree (u e) e (meets e)).trans (eq.trans (agree (u e) f touches).symm)
    exact Subtype.ext (congrArg (fun t : G.incidentEdges (u e).val => t.val)
      ((p (u e).val).injective colors))
  exact ⟨⟨c,⟨b,inj⟩,fun v => p v.val,fun _ e h => keep _ ⟨e.val,G.mem_incidentEdges.mpr h⟩ e.property,
    agree⟩⟩

end Overfull.V64.Multigraph
