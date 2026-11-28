import Overfull.BoundaryRestoreParts
import Overfull.BoundaryRecordMoves
import Overfull.FiveCrossingGraph

/-! Counting conflicts against the selected part of an actual crossing
colouring when internal edges are inserted in §4.2. -/

namespace Overfull.BoundaryInternal

open Finset SimpleGraph BoundaryRecords BoundaryCrossing
open scoped Classical

variable {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L] {d : ℕ}
    (J : SimpleGraph V) [DecidableRel J.Adj] (lab : V → L)

omit [DecidableEq V] in
private theorem crossing_color (f : J.lineGraph.Coloring (Fin d)) (Q : Finset (Fin d))
    (e : (BoundaryCrossing.graph J lab).edgeSet) {v : V} (ve : v∈e.val) (selected : f (original J lab e)∈Q) :
    f (original J lab e)∈crossingColors f lab Q v := by
  obtain ⟨e,he⟩ := e
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨adj,split⟩ := (show (BoundaryCrossing.graph J lab).Adj x y from he)
    obtain rfl|rfl := Sym2.mem_iff.mp ve
    · exact mem_filter.mpr ⟨selected,y,adj,split,rfl⟩
    · exact mem_filter.mpr ⟨selected,x,adj.symm,split.symm,congrArg f (Subtype.ext Sym2.eq_swap)⟩

/-- The colour-membership guarantee of the crossing recolouring bounds every
old eligible incidence using the original selected whole colour classes.
Only new internal edges need to be added to that degree. -/
theorem eligible_bound (K : SimpleGraph V) [DecidableRel K.Adj] (sub : K≤J)
    (f : J.lineGraph.Coloring (Fin d)) (g : (BoundaryCrossing.graph J lab).lineGraph.Coloring (Fin d))
    (Q : Finset (Fin d)) (preserved : ∀ e, g e∈Q ↔ f (original J lab e)∈Q) (v : V) :
    (eligibleAt (BoundaryCrossing.graph J lab) K g Q v).card ≤
      (crossingColors f lab Q v).card +
        ((K.incidenceFinset v).filter (fun e => e∉(BoundaryCrossing.graph J lab).edgeSet)).card := by
  let H := BoundaryCrossing.graph J lab
  let all := eligibleAt H K g Q v
  let old := all.filter (fun e => e.val∈H.edgeSet)
  let new := all.filter (fun e => e.val∉H.edgeSet)
  let toJ (e : K.edgeSet) : J.edgeSet := ⟨e.val,edgeSet_mono sub e.property⟩
  have oldMap (e : K.edgeSet) (er : e∈old) : f (toJ e)∈crossingColors f lab Q v := by
    obtain ⟨eligible,he⟩ := mem_filter.mp er
    obtain ⟨_,ve,ok⟩ := mem_filter.mp eligible
    exact crossing_color J lab f Q ⟨e.val,he⟩ ve ((preserved _).mp (ok he))
  have inj : (↑old : Set K.edgeSet).InjOn (fun e => f (toJ e)) := by
    intro e he a ha eq
    by_contra ne
    obtain ⟨_,ve,_⟩ := mem_filter.mp (mem_filter.mp he).1
    obtain ⟨_,va,_⟩ := mem_filter.mp (mem_filter.mp ha).1
    have adj : J.lineGraph.Adj (toJ e) (toJ a) := lineGraph_adj_iff_exists.mpr
      ⟨fun h => ne (Subtype.ext (congrArg (fun p : J.edgeSet => p.val) h)),v,ve,va⟩
    exact f.valid adj eq
  have earlier : old.card≤(crossingColors f lab Q v).card :=
    card_le_card_of_injOn (fun e => f (toJ e)) oldMap inj
  have later : new.card≤((K.incidenceFinset v).filter (fun e => e∉H.edgeSet)).card := by
    apply card_le_card_of_injOn (fun e : K.edgeSet => e.val) _ Subtype.val_injective.injOn
    intro e he
    obtain ⟨eligible,absent⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_incidenceFinset.mpr ⟨e.property,(mem_filter.mp eligible).2.1⟩,absent⟩
  have eq : old.card+new.card=all.card := card_filter_add_card_filter_not _
  exact eq ▸ Nat.add_le_add earlier later

end Overfull.BoundaryInternal
