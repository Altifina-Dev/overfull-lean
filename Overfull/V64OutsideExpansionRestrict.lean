import Overfull.V64AttachmentBoundsCounts
import Overfull.V64ApplicationsPetersen

/-! Inter-fiber multiplicities under restriction to an induced subgraph
containing both fibers, as required after the last singleton deletion. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E I : Type*} [Fintype E] (G : Overfull.V64.Multigraph V E)

theorem edgesBetween_inducedOn_original (U : Finset V) (X Y : Finset U) :
    ((G.inducedOn U).edgesBetween X Y).card =
      (G.edgesBetween (originalVertices U X) (originalVertices U Y)).card := by
  let H := G.inducedOn U
  have between (e : G.inducedEdges U) : e ∈ H.edgesBetween X Y ↔
      e.val ∈ G.edgesBetween (originalVertices U X) (originalVertices U Y) := by
    rw [H.mem_edgesBetween,G.mem_edgesBetween]
    exact or_congr (and_congr (mem_originalVertices (u := (H.ends e).1)).symm (mem_originalVertices (u := (H.ends e).2)).symm)
      (and_congr (mem_originalVertices (u := (H.ends e).1)).symm (mem_originalVertices (u := (H.ends e).2)).symm)
  apply card_bij (fun (e : G.inducedEdges U) _ => e.val)
  · exact fun e he => (between e).mp he
  · exact fun _ _ _ _ eq => Subtype.ext eq
  · intro e he
    have inside : e ∈ G.inducedEdges U := by
      apply G.mem_inducedEdges.mpr
      rcases G.mem_edgesBetween.mp he with ⟨a,b⟩ | ⟨a,b⟩ <;>
        exact ⟨originalVertices_subset _ _ a,originalVertices_subset _ _ b⟩
    exact ⟨⟨e,inside⟩,(between _).mpr he,rfl⟩

theorem fiber_delete_away [Fintype V] (π : V → I) (v : V) {a : I} (away : π v ≠ a) :
    originalVertices (univ.erase v) (vertexFiber (fun u : univ.erase v => π u.val) a) = vertexFiber π a := by
  ext u
  rw [originalVertices_fiber,mem_filter,mem_vertexFiber]
  constructor
  · exact fun ⟨_,_,hit⟩ => hit
  · intro hit
    have inside : u ∈ univ.erase v := mem_erase.mpr ⟨fun eq => away (eq ▸ hit),mem_univ _⟩
    exact ⟨inside,inside,hit⟩

end Overfull.V64.Multigraph
