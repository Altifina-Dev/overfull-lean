import Overfull.BoundaryInternal
import Overfull.GreedyExterior

/-! Restoration of the internal graph in §4.2, Step 6. -/

namespace Overfull.BoundaryInternal

open Finset SimpleGraph KempeSelection ExteriorParity
open scoped Classical

variable {V L : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Eligible incidences at a vertex count new edges and old edges whose colour
is selected. Previously coloured edges outside the selection consume no
available colour during the first restoration. -/
noncomputable def eligibleAt (H J : SimpleGraph V) [DecidableRel H.Adj] (f : H.lineGraph.Coloring (Fin d))
    (palette : Finset (Fin d)) [DecidableRel J.Adj] (v : V) :=
  univ.filter (fun e : J.edgeSet => v∈e.val ∧ ∀ he : e.val∈H.edgeSet, f ⟨e.val,he⟩∈palette)

private theorem room_of_degrees (H J : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel J.Adj]
    (f : H.lineGraph.Coloring (Fin d)) (palette : Finset (Fin d)) (e : J.edgeSet) {b : ℕ}
    (degree : ∀ v, (eligibleAt H J f palette v).card≤b) (space : 2*b<palette.card) :
    ((J.lineGraph.neighborFinset e).filter fun w => ∀ hw : w.val∈H.edgeSet, f ⟨w.val,hw⟩∈palette).card < palette.card := by
  let x := e.val.out.1
  let y := e.val.out.2
  have ends : e.val=s(x,y) := e.val.out_eq.symm
  have bound : (J.lineGraph.neighborFinset e).filter (fun w => ∀ hw : w.val∈H.edgeSet, f ⟨w.val,hw⟩∈palette) ⊆
      eligibleAt H J f palette x ∪ eligibleAt H J f palette y := by
    intro a ha
    obtain ⟨adj,active⟩ := mem_filter.mp ha
    obtain ⟨_,v,ve,va⟩ := lineGraph_adj_iff_exists.mp ((J.lineGraph.mem_neighborFinset e a).mp adj)
    rw [ends] at ve
    rcases Sym2.mem_iff.mp ve with rfl|rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,va,active⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,va,active⟩)
  have sum := ((card_le_card bound).trans (card_union_le ..)).trans (Nat.add_le_add (degree x) (degree y))
  omega

/-- Starting with a genuine colouring on just the crossing edges, restore
small internal links, finish private stars, and finally restore the original
edges deleted inside combined parts. Every combined part retains its
original crossing-incidence parity for every colour. -/
theorem restore_parts (H K J G : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel K.Adj]
    [DecidableRel J.Adj] [DecidableRel G.Adj] (hk : H≤K) (kj : K≤J) (jg : J≤G)
    (f : H.lineGraph.Coloring (Fin d)) (palette : Finset (Fin d)) (positive : 0<d) (b : ℕ)
    (eligible : ∀ v, (eligibleAt H K f palette v).card≤b) (space : 2*b<palette.card)
    (stars : ∀ e : J.edgeSet, e.val∉K.edgeSet → ∃ u v, e.val=s(u,v) ∧ J.degree u≤d ∧ J.degree v=1)
    (light : ∀ u v, G.Adj u v → ¬J.Adj u v → G.degree u+G.degree v < d)
    (P : L → Finset V) (internal : ∀ i u v, G.Adj u v → ¬H.Adj u v → (u∈P i ↔ v∈P i)) :
    ∃ g : G.lineGraph.Coloring (Fin d),
      (∀ e : H.edgeSet, g ⟨e.val,edgeSet_mono (hk.trans (kj.trans jg)) e.property⟩=f e) ∧
      ∀ i c, Even ((((P i).filter (fun v => hit g v c)).card:ℤ) - ((P i).filter (fun v => hit f v c)).card) := by
  obtain ⟨fk,early,_⟩ := selected_edges H K hk f palette positive (fun e _ => room_of_degrees H K f palette e eligible space)
  obtain ⟨fj,next⟩ := private_stars K J kj fk positive stars
  obtain ⟨g,late⟩ := GreedyExterior.extend_edges J G jg positive fj light
  have keep (e : H.edgeSet) : g ⟨e.val,edgeSet_mono (hk.trans (kj.trans jg)) e.property⟩=f e :=
    (late ⟨e.val,edgeSet_mono (hk.trans kj) e.property⟩).trans
      ((next ⟨e.val,edgeSet_mono hk e.property⟩).trans (early e))
  exact ⟨g,keep,fun i c => insertion_parity H G (hk.trans (kj.trans jg)) f g keep (P i) (internal i) c⟩

end Overfull.BoundaryInternal
