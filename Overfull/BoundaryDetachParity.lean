import Overfull.BoundaryDetachCuts
import Overfull.BalancePaletteCounts
import Overfull.BoundaryArmPair

/-! Label coverages in the initial proper colouring are preserved when
ordinary endpoints are detached. This transfers all individual degree sums
as well as the exceptional colour-class parity constraints. -/

namespace Overfull.BoundaryDetach.Plan

open Finset SimpleGraph PaletteBounds BalancePaletteCounts
open scoped Classical
open private pair_count from Overfull.BoundaryArmPair

variable {V : Type*} [Fintype V] [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj]
    {d : ℕ} (D : BoundaryDetach.Plan J)

private theorem by_edges (f : J.lineGraph.Coloring (Fin d)) (S : Finset V) (c : Fin d) :
    covered f (Function.Embedding.refl V) S c =
      ∑ e : J.edgeSet, if f e=c then (e.val.toFinset.filter (fun x => x∈S)).card else 0 := by
  classical
  let F := colorClass f c
  let T (e : J.edgeSet) := e.val.toFinset.filter (fun x => x∈S)
  have united : S.filter (fun v => v∈endpoints f c)=F.biUnion T := by
    ext v
    simp only [endpoints,F,T,mem_filter,mem_biUnion]
    grind
  have dis : ∀ a∈F, ∀ b∈F, a≠b → Disjoint (T a) (T b) := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro v va vb
    exact f.valid (lineGraph_adj_iff_exists.mpr ⟨ne,v,Sym2.mem_toFinset.mp (mem_filter.mp va).1,
      Sym2.mem_toFinset.mp (mem_filter.mp vb).1⟩) ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  change (S.filter (fun v => v∈endpoints f c)).card=_
  rw [united,card_biUnion (fun a ha b hb ne => dis a ha b hb ne)]
  exact sum_filter (s := univ) (p := fun e : J.edgeSet => f e=c) (f := fun e => (T e).card)

omit [DecidableRel J.Adj] in
private theorem pair_part (R : Finset D.edges) (S : Finset V) (e : J.edgeSet) :
    ((physical D R e).toFinset.filter (fun x => x∈pull D S)).card =
      (e.val.toFinset.filter fun x => x∈S).card := by
  let p := physical D R e
  have eq : s(D.parent p.out.1,D.parent p.out.2)=e.val :=
    (congrArg (fun q : Sym2 D.Vertex => q.map D.parent) p.out_eq).trans (projected D R e)
  have adj : J.Adj (D.parent p.out.1) (D.parent p.out.2) := by
    change s(D.parent p.out.1,D.parent p.out.2)∈J.edgeSet
    rw [eq]
    exact e.property
  have ne := adj.ne
  have pre : p.out.1≠p.out.2 := fun h => ne (congrArg D.parent h)
  change (p.toFinset.filter _).card=_
  have pair : p.toFinset={p.out.1,p.out.2} := by
    calc p.toFinset = s(p.out.1,p.out.2).toFinset := congrArg Sym2.toFinset p.out_eq.symm
         _ = _ := by rw [Sym2.toFinset_mk_eq]
  rw [pair,←eq,Sym2.toFinset_mk_eq,pair_count _ pre,pair_count _ ne]
  simp only [pull,mem_filter,mem_univ,true_and]

/-- The old and detached matchings of each colour cover the same number of
vertices in every union of complete parent fibres. -/
theorem covered_pull_sum (R : Finset D.edges) (f : (graph D R).lineGraph.Coloring (Fin d)) (S : Finset V) (c : Fin d) :
    covered f (Function.Embedding.refl D.Vertex) (pull D S) c =
      ∑ e : J.edgeSet, if f (D.edgeEquiv R e)=c then (e.val.toFinset.filter (fun x => x∈S)).card else 0 := by
  classical
  rw [by_edges]
  calc
    _ = ∑ e : J.edgeSet, if f (edgeEquiv D R e)=c then
        (((edgeEquiv D R e).val.toFinset).filter fun x => x∈pull D S).card else 0 :=
      (Equiv.sum_comp (edgeEquiv D R) _).symm
    _ = _ := by simp only [edge_val,pair_part]

theorem initial_covered (R : Finset D.edges) (f : J.lineGraph.Coloring (Fin d)) (S : Finset V) (c : Fin d) :
    covered (initial D R f) (Function.Embedding.refl D.Vertex) (pull D S) c =
      covered f (Function.Embedding.refl V) S c := by
  classical
  rw [covered_pull_sum,by_edges]
  simp only [initial_color]

/-- Restrict an entirely restored colouring to the original graph. -/
noncomputable def original (f : (D.graph ∅).lineGraph.Coloring (Fin d)) : J.lineGraph.Coloring (Fin d) := by
  refine Coloring.mk (fun e => f (D.edgeEquiv ∅ e)) ?_
  intro a b near
  obtain ⟨ne,v,va,vb⟩ := lineGraph_adj_iff_exists.mp near
  have member (e : J.edgeSet) (h : v∈e.val) : Sum.inl v∈(D.edgeEquiv ∅ e).val := by
    by_cases detached : e∈D.edges <;> simp only [edge_val,physical,detached,dite_true,dite_false,notMem_empty,ite_false]
    all_goals exact Sym2.mem_map.mpr ⟨v,h,rfl⟩
  exact f.valid (lineGraph_adj_iff_exists.mpr ⟨fun eq => ne ((D.edgeEquiv ∅).injective eq),Sum.inl v,member a va,member b vb⟩)

theorem original_covered (f : (D.graph ∅).lineGraph.Coloring (Fin d)) (S : Finset V) (c : Fin d) :
    covered (D.original f) (Function.Embedding.refl V) S c =
      covered f (Function.Embedding.refl D.Vertex) (D.pull S) c := by
  rw [by_edges,covered_pull_sum]
  rfl

theorem degree_sum (R : Finset D.edges) (f : J.lineGraph.Coloring (Fin d)) (S : Finset V) :
    (∑ v∈pull D S, (graph D R).degree v)=∑ v∈S, J.degree v := by
  have old := covered_degree_sum f (Function.Embedding.refl V) S
  have new := covered_degree_sum (initial D R f) (Function.Embedding.refl D.Vertex) (pull D S)
  exact new.symm.trans ((sum_congr rfl (fun c _ => initial_covered D R f S c)).trans old)

end Overfull.BoundaryDetach.Plan
