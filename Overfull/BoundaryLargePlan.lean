import Overfull.BoundaryDetach
import Overfull.BoundaryStarColors

/-! Detach exactly the large links, preserving every exceptional hub and
giving each neighbour along a large link a private vertex. -/

namespace Overfull.BoundaryDetach

open Finset SimpleGraph BoundaryRecords BoundaryStars
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj] (d : ℕ)
    (part : V → Option (Fin 5)) (α : ℝ)

private def eligible (e : J.edgeSet) : Prop :=
  ∃ (u v : V) (i : Fin 5), part u=none ∧ part v=some i ∧ Large J d part α u i ∧ e.val=s(u,v)

noncomputable def largePlan : Plan J := by
  classical
  let selected := univ.filter (eligible J d part α)
  have data (e : selected) : eligible J d part α e.val := (mem_filter.mp e.property).2
  choose hub tip label a b c h using data
  exact ⟨selected,hub,tip,h⟩

omit [DecidableEq V] in
theorem largePlan_roles (e : (largePlan J d part α).edges) :
    part ((largePlan J d part α).hub e)=none ∧ ∃ i, part ((largePlan J d part α).tip e)=some i ∧
      Large J d part α ((largePlan J d part α).hub e) i := by
  classical
  let selected := univ.filter (eligible J d part α)
  have data (e : selected) : eligible J d part α e.val := (mem_filter.mp e.property).2
  exact ⟨(data e).choose_spec.choose_spec.choose_spec.1,_,(data e).choose_spec.choose_spec.choose_spec.2.1,
    (data e).choose_spec.choose_spec.choose_spec.2.2.1⟩

namespace Plan

variable {J d part α} (D : Plan J)

omit [Fintype V] [DecidableRel J.Adj] in
theorem parent_adj {R : Finset D.edges} {v w : D.Vertex} (adj : (D.graph R).Adj v w) :
    J.Adj (D.parent v) (D.parent w) := by
  obtain ⟨_,e,eq⟩ := adj
  have old : e.val=s(D.parent v,D.parent w) :=
    ((D.projected R e).symm.trans (congrArg (fun p : Sym2 D.Vertex => p.map D.parent) eq))
  change s(D.parent v,D.parent w)∈J.edgeSet
  rw [←old]
  exact e.property

omit [Fintype V] [DecidableRel J.Adj] in
private theorem neighbor_inj {R : Finset D.edges} (v : D.Vertex) {x y : D.Vertex}
    (vx : (D.graph R).Adj v x) (vy : (D.graph R).Adj v y) (h : D.parent x=D.parent y) : x=y := by
  obtain ⟨_,e,eq⟩ := vx
  obtain ⟨_,f,other⟩ := vy
  have orig : e=f := Subtype.ext (calc
    e.val = s(D.parent v,D.parent x) := (D.projected R e).symm.trans (congrArg (fun p : Sym2 D.Vertex => p.map D.parent) eq)
    _ = s(D.parent v,D.parent y) := by rw [h]
    _ = f.val := (congrArg (fun p : Sym2 D.Vertex => p.map D.parent) other.symm).trans (D.projected R f))
  exact Sym2.congr_right.mp (eq.symm.trans (orig ▸ other))

theorem link_le (R : Finset D.edges) (tag : V → Option (Fin 5)) (u : D.Vertex) (i : Fin 5) :
    (link (D.graph R) (tag ∘ D.parent) u i).card ≤ (link J tag (D.parent u) i).card := by
  apply card_le_card_of_injOn D.parent
  · intro x hx
    obtain ⟨nb,lab⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(J.mem_neighborFinset ..).mpr (parent_adj D (((D.graph R).mem_neighborFinset ..).mp nb)),lab⟩
  · intro x hx y hy h
    exact neighbor_inj D u (((D.graph R).mem_neighborFinset ..).mp (mem_filter.mp hx).1)
      (((D.graph R).mem_neighborFinset ..).mp (mem_filter.mp hy).1) h

omit [Fintype V] [DecidableRel J.Adj] in
private theorem inr_adj (e : D.edges) (w : D.Vertex) :
    (D.graph univ).Adj (.inr e) w ↔ w=.inl (D.hub e) := by
  constructor
  · rintro ⟨_,old,eq⟩
    by_cases selected : old∈D.edges
    · simp only [physical,selected,dite_true,mem_univ,ite_true] at eq
      rcases Sym2.eq_iff.mp eq with ⟨impossible,_⟩|⟨wEq,eEq⟩
      · contradiction
      · exact (Sum.inr.inj eEq ▸ wEq).symm
    · have bad : Sum.inr e∈D.physical univ old := eq ▸ Sym2.mem_mk_left ..
      simp only [physical,selected,dite_false,Sym2.mem_map] at bad
      obtain ⟨_,_,impossible⟩ := bad
      contradiction
  · rintro rfl
    refine ⟨Sum.inr_ne_inl,e.val,?_⟩
    simpa only [physical,e.property,dite_true,mem_univ,ite_true] using
      (Sym2.eq_swap : s(Sum.inl (D.hub e),Sum.inr e)=s(Sum.inr e,Sum.inl (D.hub e)))

end Plan

/-- Every large link in the resulting graph consists entirely of private
ends. The label of each separated end is the original label of its parent. -/
theorem largePlan_private :
    let D := largePlan J d part α
    HasPrivateLarge (D.graph univ) d (part ∘ D.parent) α := by
  classical
  intro D u hu i large x ux xi w
  have orig : Large J d part α (D.parent u) i := large.trans (by exact_mod_cast D.link_le univ part u i)
  obtain ⟨_,e,eq⟩ := ux
  have eo : e.val=s(D.parent u,D.parent x) := (D.projected univ e).symm.trans
    (congrArg (fun p : Sym2 D.Vertex => p.map D.parent) eq)
  have en : e∈D.edges := by
    apply mem_filter.mpr
    exact ⟨mem_univ _,D.parent u,D.parent x,i,hu,xi,orig,eo⟩
  let a : D.edges := ⟨e,en⟩
  have pe : s(Sum.inl (D.hub a),Sum.inr a)=s(u,x) := by
    simpa only [Plan.physical,en,dite_true,mem_univ,ite_true] using eq
  rcases Sym2.eq_iff.mp pe with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact D.inr_adj a w
  · obtain ⟨j,tag,_⟩ := (largePlan_roles J d part α a).2
    have eq : (none : Option (Fin 5))=some j := hu.symm.trans tag
    cases eq

end Overfull.BoundaryDetach
