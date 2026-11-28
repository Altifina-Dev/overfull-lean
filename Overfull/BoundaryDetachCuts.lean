import Overfull.BoundaryDetach

/-! Native cuts, cut incidences, and degrees after detaching private ends. -/

namespace Overfull.BoundaryDetach.Plan

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj] (D : Plan J)

noncomputable def pull (S : Finset V) : Finset D.Vertex := univ.filter fun v => D.parent v∈S

private theorem inventory {W E : Type*} [Fintype W] [DecidableEq W] [Fintype E] (H : SimpleGraph W) [DecidableRel H.Adj]
    (eqv : E ≃ H.edgeSet) (P : Sym2 W → Prop) [DecidablePred P] :
    (H.edgeFinset.filter P).card = (univ.filter (fun e : E => P (eqv e).val)).card := by
  let m : E ↪ Sym2 W := eqv.toEmbedding.trans (Function.Embedding.subtype _)
  have ground : (univ : Finset E).map m=H.edgeFinset := by
    ext p
    constructor
    · intro h
      obtain ⟨e,_,rfl⟩ := mem_map.mp h
      exact mem_edgeFinset.mpr (eqv e).property
    · intro hp
      obtain ⟨e,he⟩ := eqv.surjective ⟨p,mem_edgeFinset.mp hp⟩
      exact mem_map.mpr ⟨e,mem_univ _,congrArg Subtype.val he⟩
  rw [←ground,filter_map,card_map]
  rfl

private abbrev crossing {W : Type*} [Fintype W] [DecidableEq W] (S : Finset W) (e : Sym2 W) :=
  ¬e.toFinset⊆S ∧ ¬e.toFinset⊆Sᶜ

omit [DecidableRel J.Adj] in
private theorem crosses (R : Finset D.edges) (S : Finset V) (e : J.edgeSet) :
    crossing (pull D S) (physical D R e) ↔ crossing S e.val := by
  let p := physical D R e
  have mapped (q : Sym2 D.Vertex) : crossing (pull D S) q ↔ crossing S (q.map D.parent) := by
    induction q using Sym2.inductionOn with
    | _ x y =>
      simp [crossing,pull,Sym2.toFinset_mk_eq,insert_subset_iff]
  simpa only [p,projected] using mapped p

/-- The cut of a whole set of labels contains exactly the same physical edges
before and after endpoint detachment. -/
theorem cut_card (R : Finset D.edges) (S : Finset V) :
    (graphCutEdges (graph D R) (pull D S)).card=(graphCutEdges J S).card := by
  change ((graph D R).edgeFinset.filter (crossing (pull D S))).card = (J.edgeFinset.filter (crossing S)).card
  rw [inventory _ (edgeEquiv D R),inventory _ (Equiv.refl J.edgeSet)]
  apply congrArg Finset.card
  apply Finset.ext
  intro e
  constructor
  · intro h
    exact mem_filter.mpr ⟨mem_univ _,(crosses D R S e).mp (mem_filter.mp h).2⟩
  · intro h
    exact mem_filter.mpr ⟨mem_univ _,(crosses D R S e).mpr (mem_filter.mp h).2⟩

/-- A separated physical vertex uses a subset of the cut incidences at its
original parent, including when many private leaves represent that parent. -/
theorem cut_incidence (R : Finset D.edges) (S : Finset V) (v : D.Vertex) :
    ((graphCutEdges (graph D R) (pull D S)).filter fun e => v∈e).card ≤
      ((graphCutEdges J S).filter fun e => D.parent v∈e).card := by
  change (((graph D R).edgeFinset.filter (crossing (pull D S))).filter fun e => v∈e).card ≤
    ((J.edgeFinset.filter (crossing S)).filter fun e => D.parent v∈e).card
  rw [filter_filter,filter_filter,inventory _ (edgeEquiv D R),inventory _ (Equiv.refl J.edgeSet)]
  apply card_le_card
  intro e he
  obtain ⟨_,cut,inc⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem_univ _,(crosses D R S e).mp cut,parent_mem D R e v inc⟩

theorem degree_le (R : Finset D.edges) (v : D.Vertex) : (graph D R).degree v ≤ J.degree (D.parent v) := by
  rw [←card_incidenceFinset_eq_degree,←card_incidenceFinset_eq_degree,
    incidenceFinset_eq_filter,incidenceFinset_eq_filter,inventory _ (edgeEquiv D R),inventory _ (Equiv.refl J.edgeSet)]
  exact card_le_card (fun e he => mem_filter.mpr ⟨mem_univ _,parent_mem D R e v (mem_filter.mp he).2⟩)

/-- Every incidence at an exceptional original vertex remains at that vertex,
because only ordinary endpoints are detached. -/
theorem exceptional_degree (R : Finset D.edges) (u : V) (untouched : ∀ e∈R, D.tip e≠u) :
    (graph D R).degree (.inl u)=J.degree u := by
  rw [←card_incidenceFinset_eq_degree,←card_incidenceFinset_eq_degree,
    incidenceFinset_eq_filter,incidenceFinset_eq_filter,inventory _ (edgeEquiv D R),inventory _ (Equiv.refl J.edgeSet)]
  apply congrArg Finset.card
  apply Finset.ext
  intro e
  constructor
  · intro he
    exact mem_filter.mpr ⟨mem_univ _,parent_mem D R e (.inl u) (mem_filter.mp he).2⟩
  · intro he
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have h : u∈e.val := (mem_filter.mp he).2
    change Sum.inl u∈D.physical R e
    by_cases selected : e∈D.edges
    · by_cases active : (⟨e,selected⟩ : D.edges)∈R
      · simp only [physical,selected,dite_true,active,ite_true,Sym2.mem_iff,Sum.inl.injEq,Sum.inl_ne_inr,or_false]
        rw [D.ends ⟨e,selected⟩] at h
        exact (Sym2.mem_iff.mp h).resolve_right (untouched ⟨e,selected⟩ active).symm
      · simp only [physical,selected,dite_true,active,ite_false]
        exact Sym2.mem_map.mpr ⟨u,h,rfl⟩
    · simp only [physical,selected,dite_false]
      exact Sym2.mem_map.mpr ⟨u,h,rfl⟩

end Overfull.BoundaryDetach.Plan
