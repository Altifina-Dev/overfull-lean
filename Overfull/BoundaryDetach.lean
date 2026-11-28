import Overfull.BoundaryCrossingBudget
import Overfull.ExteriorParity

/-! Giving every edge of a large link its own private end. The original
edge inventory is retained throughout the detachment. -/

namespace Overfull.BoundaryDetach

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V] (J : SimpleGraph V)

/-- The chosen original edges, oriented from exceptional hubs toward the
ordinary parts where their private ends are placed. -/
structure Plan where
  edges : Finset J.edgeSet
  hub : edges → V
  tip : edges → V
  ends : ∀ e, e.val.val=s(hub e,tip e)

namespace Plan

variable {J} (D : Plan J)
abbrev Vertex := V ⊕ D.edges

def parent : D.Vertex → V := Sum.elim id D.tip

noncomputable def physical (R : Finset D.edges) (e : J.edgeSet) : Sym2 D.Vertex :=
  if h : e∈D.edges then
    if (⟨e,h⟩ : D.edges)∈R then s(Sum.inl (D.hub ⟨e,h⟩),Sum.inr ⟨e,h⟩) else e.val.map Sum.inl
  else e.val.map Sum.inl

theorem projected (R : Finset D.edges) (e : J.edgeSet) : (physical D R e).map D.parent=e.val := by
  by_cases selected : e∈D.edges
  · by_cases active : (⟨e,selected⟩ : D.edges)∈R
    · simpa [physical,selected,active,parent] using (D.ends ⟨e,selected⟩).symm
    · simp [physical,selected,active,Sym2.map_map,parent,Function.comp_def]
  · simp [physical,selected,Sym2.map_map,parent,Function.comp_def]

theorem physical_injective (R : Finset D.edges) : Function.Injective (physical D R) := by
  intro e f eq
  apply Subtype.ext
  rw [←projected D R e,←projected D R f,eq]

/-- The native simple graph for any intermediate set of still-private ends. -/
def graph (R : Finset D.edges) : SimpleGraph D.Vertex where
  Adj x y := x≠y ∧ ∃ e, physical D R e=s(x,y)
  symm := ⟨fun _ _ ⟨ne,e,eq⟩ => ⟨ne.symm,e,eq.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance (R : Finset D.edges) : DecidableRel (graph D R).Adj := fun _ _ => Classical.propDecidable _

private theorem oriented (R : Finset D.edges) (e : J.edgeSet) :
    (physical D R e).out.1≠(physical D R e).out.2 := by
  let p := physical D R e
  have old : s(D.parent p.out.1,D.parent p.out.2)=e.val :=
    (congrArg (fun q : Sym2 D.Vertex => q.map D.parent) p.out_eq).trans (projected D R e)
  have adj : J.Adj (D.parent p.out.1) (D.parent p.out.2) := by
    change s(D.parent p.out.1,D.parent p.out.2)∈J.edgeSet
    rw [old]
    exact e.property
  exact fun diff => adj.ne (congrArg D.parent diff)

noncomputable def edgeEquiv (R : Finset D.edges) : J.edgeSet ≃ (graph D R).edgeSet := by
  let f (e : J.edgeSet) : (graph D R).edgeSet := ⟨physical D R e,by
    let p := physical D R e
    have yes : (graph D R).Adj p.out.1 p.out.2 := ⟨oriented D R e,e,p.out_eq.symm⟩
    change p∈(graph D R).edgeSet
    rw [←p.out_eq]
    exact yes⟩
  apply Equiv.ofBijective f
  constructor
  · intro e g eq
    exact physical_injective D R (congrArg (fun y : (graph D R).edgeSet => y.val) eq)
  · rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨_,old,eq⟩ := (show (graph D R).Adj x y from he)
      exact ⟨old,Subtype.ext eq⟩

theorem edge_val (R : Finset D.edges) (e : J.edgeSet) : ((edgeEquiv D R) e).val=physical D R e := rfl

theorem parent_mem (R : Finset D.edges) (e : J.edgeSet) (v : D.Vertex) (hv : v∈physical D R e) : D.parent v∈e.val := by
  rw [←projected D R e]
  exact Sym2.mem_map.mpr ⟨v,hv,rfl⟩

/-- The old proper colouring remains proper when the new private ends are
separated, with each individual physical edge keeping its original colour. -/
noncomputable def initial {C : Type*} (R : Finset D.edges) (f : J.lineGraph.Coloring C) :
    (graph D R).lineGraph.Coloring C := by
  refine Coloring.mk (fun e => f ((edgeEquiv D R).symm e)) ?_
  intro a b adj
  obtain ⟨ne,v,va,vb⟩ := lineGraph_adj_iff_exists.mp adj
  apply f.valid (lineGraph_adj_iff_exists.mpr ⟨fun eq => ne ((edgeEquiv D R).symm.injective eq),D.parent v,?_,?_⟩)
  · apply parent_mem D R _ v
    rw [←edge_val D R,(edgeEquiv D R).apply_symm_apply]
    exact va
  · apply parent_mem D R _ v
    rw [←edge_val D R,(edgeEquiv D R).apply_symm_apply]
    exact vb

theorem initial_color {C : Type*} (R : Finset D.edges) (f : J.lineGraph.Coloring C) (e : J.edgeSet) :
    initial D R f ((edgeEquiv D R) e)=f e := congrArg f ((edgeEquiv D R).symm_apply_apply e)

theorem edge_count [Fintype V] [DecidableRel J.Adj] (R : Finset D.edges) : (graph D R).edgeFinset.card=J.edgeFinset.card := by
  simpa only [←SimpleGraph.card_edgeSet] using Fintype.card_congr (edgeEquiv D R).symm

end Plan

end Overfull.BoundaryDetach
