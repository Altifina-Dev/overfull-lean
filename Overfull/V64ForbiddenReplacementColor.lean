import Overfull.V64CriticalMatchingSupport
import Overfull.V64VertexReplacement
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-! Transporting a vertex coloring through a replacement with an
attachment pairing that respects the endpoint colors. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E W F C : Type*} (G : Multigraph V E) (L : Multigraph W F)

def ProperVertex (c : V → C) : Prop := ∀ e, c (G.ends e).1 ≠ c (G.ends e).2

theorem ProperVertex.incident_ne {c : V → C} (h : G.ProperVertex c) {u v : V} {e : E}
    (hu : G.Incident u e) (hv : G.Incident v e) (ne : u ≠ v) : c u ≠ c v := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact (ne rfl).elim
  · exact h e
  · exact (h e).symm
  · exact (ne rfl).elim

theorem ProperVertex.colorable_support [Fintype E] {p : ℕ} {c : V → Fin p} (h : G.ProperVertex c) :
    G.bundleSupport.Colorable p := by
  refine ⟨SimpleGraph.Coloring.mk c (fun {u v} adj => ?_)⟩
  obtain ⟨e,he⟩ := (G.edge_mem_bundleSupport s(u,v)).mp adj
  have ends := G.unorderedEnds_eq_iff_joins.mp (G.mem_bundle_iff.mp he)
  have ne := h e
  rcases ends with eq | eq <;> rw [eq] at ne
  · exact ne
  · exact ne.symm

variable [Fintype V] [Fintype E] [Fintype W] [Fintype F]

omit [Fintype V] in
theorem properVertex_replace (x : V) (z : W) (pairing : G.incidentEdges x ≃ L.incidentEdges z)
    {c : V → C} {b : W → C} (old : G.ProperVertex c) (new : L.ProperVertex b)
    (compatible : ∀ a : G.incidentEdges x, c (G.otherEnd x a.val) ≠ b (L.otherAt z (pairing a)).val) :
    (G.replaceVertex L x z pairing).ProperVertex (Sum.elim (fun v => c v.val) (fun v => b v.val)) := by
  let S := G.replaceVertex L x z pairing
  let paint : ReplacementVertex x z → C := Sum.elim (fun v => c v.val) (fun v => b v.val)
  have cross (e : E) (u : {v : V // v ≠ x}) (v : {w : W // w ≠ z})
      (a : S.Incident (.inl u) (.inl e)) (h : S.Incident (.inr v) (.inl e)) : c u.val ≠ b v.val := by
    obtain ⟨hit,inc⟩ := (G.right_incident_old_iff L x z pairing v e).mp h
    let label : G.incidentEdges x := ⟨e,G.mem_incidentEdges.mpr hit⟩
    have target := (L.otherAt_eq_iff z (pairing label) v).mpr inc
    have source := G.otherEnd_eq hit ((G.left_incident_old_iff L x z pairing u e).mp a) u.property
    simpa only [label,source,target] using compatible label
  have prop (e) (u v : ReplacementVertex x z) (hu : S.Incident u e) (hv : S.Incident v e) (ne : u ≠ v) : paint u ≠ paint v := by
    rcases e with e | e
    · rcases u with u | u <;> rcases v with v | v
      · exact old.incident_ne G ((G.left_incident_old_iff L x z pairing u e).mp hu)
          ((G.left_incident_old_iff L x z pairing v e).mp hv) (fun eq => ne (congrArg Sum.inl (Subtype.ext eq)))
      · exact cross e u v hu hv
      · exact (cross e v u hv hu).symm
      · obtain ⟨hit,a⟩ := (G.right_incident_old_iff L x z pairing u e).mp hu
        obtain ⟨_,a'⟩ := (G.right_incident_old_iff L x z pairing v e).mp hv
        exact (ne (congrArg Sum.inr (((L.otherAt_eq_iff z _ u).mpr a).symm.trans ((L.otherAt_eq_iff z _ v).mpr a')))).elim
    · rcases u with u | u
      · exact (G.left_not_incident_internal L x z pairing u e hu).elim
      rcases v with v | v
      · exact (G.left_not_incident_internal L x z pairing v e hv).elim
      · exact new.incident_ne L ((G.right_incident_internal_iff L x z pairing u e).mp hu)
          ((G.right_incident_internal_iff L x z pairing v e).mp hv) (fun eq => ne (congrArg Sum.inr (Subtype.ext eq)))
  exact fun e => prop e _ _ (Or.inl rfl) (Or.inr rfl) (S.loopless _)

end Overfull.V64.Multigraph
