import Overfull.V64ApplicationsPetersen
import Overfull.V64VertexReplacement

/-! Edge-copy calculations and restriction of a matching cover after
vertex deletion, used for the sharp examples of arbitrary order. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype E] (G : Overfull.V64.Multigraph V E)

theorem multiplicity_inducedOn (U : Finset V) (a b : U) :
    (G.inducedOn U).multiplicity a b = G.multiplicity a.val b.val := by
  have pair (e : G.inducedEdges U) : (G.inducedOn U).Joins a b e ↔ G.Joins a.val b.val e.val := by
    simp [Joins,inducedOn,Prod.ext_iff,Subtype.ext_iff]
  apply card_bij (fun (e : G.inducedEdges U) _ => e.val)
  · intro e he
    exact mem_filter.mpr ⟨mem_univ _,(pair _).mp (mem_filter.mp he).2⟩
  · exact fun _ _ _ _ eq => Subtype.ext eq
  · intro e he
    have joins : G.Joins a.val b.val e := (mem_filter.mp he).2
    have internal : e ∈ G.inducedEdges U := by
      rw [G.mem_inducedEdges]
      rcases joins with eq | eq <;> simp [eq,a.property,b.property]
    exact ⟨⟨e,internal⟩,mem_filter.mpr ⟨mem_univ _,(pair _).mpr joins⟩,rfl⟩

theorem matchingCover_inducedOn {t d : ℕ} (cover : G.MatchingCover t d) (U : Finset V) :
    (G.inducedOn U).MatchingCover t d := by
  classical
  obtain ⟨M,matching,occurs⟩ := cover
  let restricted (j : Fin d) : Finset (G.inducedEdges U) := univ.filter (fun f => f.val ∈ M j)
  have mem (j : Fin d) (f : G.inducedEdges U) : f ∈ restricted j ↔ f.val ∈ M j := by simp [restricted]
  refine ⟨restricted, ?_, ?_⟩
  · intro j v e f he hf meetsE meetsF
    exact Subtype.ext (matching j ((mem _ _).mp he) ((mem _ _).mp hf)
      ((G.incident_inducedOn_iff v e).mp meetsE) ((G.incident_inducedOn_iff v f).mp meetsF))
  · intro e
    simpa only [mem] using occurs e.val

variable [Fintype V]

theorem degree_vertexDeletion (z : V) (v : ↥((univ : Finset V).erase z)) :
    (G.vertexDeletion z).degree v = G.degree v.val - G.multiplicity v.val z := by
  classical
  let X := (univ : Finset V).erase z
  let H := G.vertexDeletion z
  have alive : v.val ≠ z := (mem_erase.mp v.property).1
  have inside (e : E) : e ∈ G.inducedEdges X ↔ ¬ G.Incident z e := by simp [X,Incident,eq_comm]
  have surviving (e : E) (hv : G.Incident v.val e) :
      e ∉ G.parallelEdges v.val z ↔ e ∈ G.inducedEdges X := by
    rw [inside]
    simp [parallelEdges,joins_iff_incident_distinct,alive,hv]
  have sub : G.parallelEdges v.val z ⊆ G.incidentEdges v.val := by
    intro e he
    exact G.mem_incidentEdges.mpr (((G.joins_iff_incident_distinct _ _ e).mp (mem_filter.mp he).2).2.1)
  change (H.incidentEdges v).card = (G.incidentEdges v.val).card - (G.parallelEdges v.val z).card
  rw [← card_sdiff_of_subset sub]
  apply card_bij (fun (e : G.inducedEdges X) _ => e.val)
  · intro e he
    have hv := (G.incident_inducedOn_iff v e).mp (H.mem_incidentEdges.mp he)
    exact mem_sdiff.mpr ⟨G.mem_incidentEdges.mpr hv,(surviving e.val hv).mpr e.property⟩
  · exact fun _ _ _ _ same => Subtype.ext same
  · intro e he
    have inc := G.mem_incidentEdges.mp (mem_sdiff.mp he).1
    let f : G.inducedEdges X := ⟨e,(surviving e inc).mp (mem_sdiff.mp he).2⟩
    exact ⟨f,H.mem_incidentEdges.mpr ((G.incident_inducedOn_iff v f).mpr inc),rfl⟩

end Overfull.V64.Multigraph
