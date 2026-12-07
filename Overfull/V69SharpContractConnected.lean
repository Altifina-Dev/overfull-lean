import Overfull.V69SharpFiveProperties

/-! Connectivity descends through a surjective vertex contraction, and
any incident edge deletion suffices to color the corresponding vertex
deletion. -/

namespace Overfull.V69.Sharp

open Finset Overfull.V64 Overfull.V64.Multigraph
open scoped Classical

variable {V E W : Type} [Fintype V] [Fintype E] [Fintype W]

theorem connected_contract (G : Multigraph V E) (π : V → W) (onto : Function.Surjective π)
    (connected : G.Connected) : (G.contract π).Connected := by
  obtain ⟨⟨v⟩,cuts⟩ := connected
  refine ⟨⟨π v⟩,?_⟩
  intro X hx proper
  obtain ⟨x,hx⟩ := hx
  obtain ⟨u,hu⟩ := onto x
  have non : (liftedShore π X).Nonempty := ⟨u,(mem_liftedShore π X u).mpr (hu ▸ hx)⟩
  have small : liftedShore π X ≠ univ := by
    intro all
    apply proper
    apply eq_univ_iff_forall.mpr
    intro z
    obtain ⟨w,rfl⟩ := onto z
    exact (mem_liftedShore π X w).mp (all ▸ mem_univ w)
  obtain ⟨e,he⟩ := cuts _ non small
  have h := (G.crosses_iff_ends _ e).mp he
  simp only [mem_liftedShore] at h
  have diff : π (G.ends e).1 ≠ π (G.ends e).2 := by rintro eq; simp [eq] at h
  exact ⟨⟨e,diff⟩,((G.contract π).crosses_iff_ends X _).mpr h⟩

omit [Fintype W] in
theorem deletion_from_incident (G : Multigraph V E) {D : ℕ} (e : E) (v : V)
    (hit : G.Incident v e) (col : (G.onEdges (univ.erase e)).Colorable D) :
    (G.vertexDeletion v).Colorable D := by
  classical
  apply G.colorable_deleted_of_removeCopies {e} v (fun _ h => mem_singleton.mp h ▸ hit)
  unfold removeCopies
  apply G.colorable_onEdges_mono _ col
  intro f hf
  simpa using hf

omit [Fintype W] in
theorem proper_shores_from_deletions (G : Multigraph V E) {D : ℕ}
    (color : ∀ v, (G.vertexDeletion v).Colorable D) {X : Finset V} (proper : X ≠ univ) :
    (G.inducedOn X).Colorable D := by
  classical
  obtain ⟨v,out⟩ : ∃ v, v ∉ X := by simpa [eq_univ_iff_forall] using proper
  have inc : X ⊆ univ.erase v := fun u hu => mem_erase.mpr ⟨fun h => out (h ▸ hu),mem_univ _⟩
  obtain ⟨c,hc⟩ := color v
  let j (e : G.inducedEdges X) : G.inducedEdges (univ.erase v) := ⟨e.val,G.mem_inducedEdges.mpr
    ⟨inc (G.mem_inducedEdges.mp e.property).1,inc (G.mem_inducedEdges.mp e.property).2⟩⟩
  refine ⟨c ∘ j,?_⟩
  intro u e f he hf same
  let w : univ.erase v := ⟨u.val,inc u.property⟩
  have eq := @hc w (j e) (j f) ((G.incident_inducedOn_iff w (j e)).mpr ((G.incident_inducedOn_iff u e).mp he))
    ((G.incident_inducedOn_iff w (j f)).mpr ((G.incident_inducedOn_iff u f).mp hf)) same
  exact Subtype.ext (congrArg (fun x : G.inducedEdges (univ.erase v) => x.val) eq)

end Overfull.V69.Sharp
