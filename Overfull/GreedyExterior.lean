import Overfull.SignedBalancing

/-! Greedy extension over the within-shore edges before signed balancing. -/

namespace Overfull.GreedyExterior
open Finset SimpleGraph
open scoped Classical

variable {X V : Type*}

private theorem extend_vertices [Fintype X] [DecidableEq X] (J : SimpleGraph X)
    [DecidableRel J.Adj] (S : Finset X) {d : ℕ} (base : X → Fin d)
    (valid : ∀ x ∈ S, ∀ y ∈ S, J.Adj x y → base x≠base y)
    (small : ∀ x ∉ S, J.degree x < d) :
    ∃ f : J.Coloring (Fin d), ∀ x ∈ S, f x=base x := by
  have extend (T : Finset X) (dis : Disjoint S T) : ∃ f : X → Fin d,
      (∀ x ∈ S, f x=base x) ∧ ∀ x ∈ S ∪ T, ∀ y ∈ S ∪ T, J.Adj x y → f x≠f y := by
    induction T using Finset.induction_on with
    | empty => exact ⟨base,fun _ _ => rfl,by simpa using valid⟩
    | insert v T miss ih =>
      have vs : v ∉ S := fun h => disjoint_left.mp dis h (mem_insert_self ..)
      obtain ⟨h,keep,prop⟩ := ih (dis.mono_right (subset_insert ..))
      let used := (J.neighborFinset v).image h
      have less : used.card < Fintype.card (Fin d) := by
        rw [Fintype.card_fin]
        exact card_image_le.trans_lt ((J.card_neighborFinset_eq_degree v).symm ▸ small v vs)
      obtain ⟨c,absent⟩ : ∃ c, c ∉ used := by
        by_contra! all
        rw [eq_univ_iff_forall.mpr all,card_univ] at less
        exact less.false
      let f (x : X) := if x=v then c else h x
      have others {x : X} (seen : x∈S ∪ insert v T) (ne : x≠v) : x ∈ S ∪ T := by
        simpa [ne] using seen
      have notColor {x} (adj : J.Adj v x) : h x≠c :=
        fun eq => absent (eq ▸ mem_image_of_mem h ((J.mem_neighborFinset v x).mpr adj))
      refine ⟨f,fun x hx => by simp [f,ne_of_mem_of_not_mem hx vs,keep x hx],?_⟩
      intro x hx y hy edge
      by_cases xv : x=v
      · subst x
        have yv := edge.ne.symm
        simp [f,yv,(notColor edge).symm]
      by_cases yv : y=v
      · subst y; simp [f,xv,notColor edge.symm]
      · simpa [f,xv,yv] using prop x (others hx xv) y (others hy yv) edge
  obtain ⟨f,keep,proper⟩ := extend Sᶜ disjoint_compl_right
  exact ⟨Coloring.mk f (fun {x y} h => proper x (by simp) y (by simp) h),keep⟩

variable [Fintype V] [DecidableEq V]

private theorem line_degree_le (J : SimpleGraph V) [DecidableRel J.Adj]
    (e : J.edgeSet) (u v : V) (ends : e.val=s(u,v)) :
    J.lineGraph.degree e ≤ J.degree u + J.degree v := by
  let both := J.incidenceFinset u ∪ J.incidenceFinset v
  have inc (x : J.lineGraph.neighborSet e) : x.val.val ∈ both := by
    obtain ⟨_,w,hw,hx⟩ := lineGraph_adj_iff_exists.mp x.property
    rw [ends] at hw
    obtain rfl|rfl := Sym2.mem_iff.mp hw
    · exact mem_union_left _ (mem_incidenceFinset.mpr ⟨x.val.property,hx⟩)
    · exact mem_union_right _ (mem_incidenceFinset.mpr ⟨x.val.property,hx⟩)
  let m (x : J.lineGraph.neighborSet e) : both := ⟨x.val.val,inc x⟩
  have inj : Function.Injective m := fun _ _ eq =>
    Subtype.ext (Subtype.ext (congrArg (fun z : both => z.val) eq))
  have small := Fintype.card_le_of_injective m inj
  rw [J.lineGraph.card_neighborSet_eq_degree,Fintype.card_coe] at small
  exact small.trans ((card_union_le (J.incidenceFinset u) (J.incidenceFinset v)).trans_eq (congrArg₂ (·+·)
    (J.card_incidenceFinset_eq_degree u) (J.card_incidenceFinset_eq_degree v)))

/-- All newly inserted edges have both endpoints of sufficiently small
degree in the *final* graph. The original colouring is retained edgewise. -/
theorem extend_edges (H J : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel J.Adj]
    (sub : H ≤ J) {d : ℕ} (hd : 0<d) (f : H.lineGraph.Coloring (Fin d))
    (small : ∀ u v, J.Adj u v → ¬ H.Adj u v → J.degree u+J.degree v < d) :
    ∃ h : J.lineGraph.Coloring (Fin d), ∀ e : H.edgeSet, h ⟨e.val,edgeSet_mono sub e.property⟩=f e := by
  let S := univ.filter (fun e : J.edgeSet => e.val ∈ H.edgeSet)
  let base (e : J.edgeSet) : Fin d := if he : e.val ∈ H.edgeSet then f ⟨e.val,he⟩ else ⟨0,hd⟩
  have valid : ∀ x∈S, ∀ y∈S, J.lineGraph.Adj x y → base x≠base y := by
    intro x hx y hy adj
    have mx := (mem_filter.mp hx).2
    have my := (mem_filter.mp hy).2
    obtain ⟨ne,v,hv,hw⟩ := lineGraph_adj_iff_exists.mp adj
    have a : H.lineGraph.Adj ⟨x.val,mx⟩ ⟨y.val,my⟩ :=
      lineGraph_adj_iff_exists.mpr ⟨fun eq => ne (Subtype.ext (congrArg (fun z : H.edgeSet => z.val) eq)),v,hv,hw⟩
    simpa only [base,dite_eq_left mx,dite_eq_left my] using f.valid a
  have degree (e : J.edgeSet) (out : e ∉ S) : J.lineGraph.degree e < d := by
    let u := e.val.out.1
    let v := e.val.out.2
    have atE : e.val=s(u,v) := e.val.out_eq.symm
    have yes : J.Adj u v := J.mem_edgeSet.mp (atE ▸ e.property)
    have no : ¬ H.Adj u v := fun h => out (mem_filter.mpr ⟨mem_univ _,atE ▸ H.mem_edgeSet.mpr h⟩)
    exact (line_degree_le J e u v atE).trans_lt (small u v yes no)
  obtain ⟨h,keep⟩ := extend_vertices J.lineGraph S base valid degree
  refine ⟨h,fun e => ?_⟩
  rw [keep _ (mem_filter.mpr ⟨mem_univ _,e.property⟩)]
  simp [base,e.property]

end Overfull.GreedyExterior
