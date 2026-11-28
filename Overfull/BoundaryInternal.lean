import Overfull.ExteriorParity

/-! Greedy restoration of internal edges using only the selected colours,
and exact completion of the remaining private stars. -/

namespace Overfull.BoundaryInternal

open Finset SimpleGraph KempeSelection
open scoped Classical

variable {X C : Type*} [Fintype X] [DecidableEq X] [DecidableEq C]

/-- An old vertex may have an unselected colour. Only neighbours which
use a selected colour or are still to be coloured consume a new colour. -/
private theorem extend_selected (K : SimpleGraph X) [DecidableRel K.Adj]
    (old : Finset X) (paint : X → C) (palette : Finset C)
    (proper : ∀ x ∈ old, ∀ y ∈ old, K.Adj x y → paint x≠paint y)
    (room : ∀ x ∉ old, ((K.neighborFinset x).filter fun y => y∉old ∨ paint y∈palette).card < palette.card) :
    ∃ g : K.Coloring C, (∀ x ∈ old, g x=paint x) ∧ ∀ x ∉ old, g x∈palette := by
  let active := fun y => y∉old ∨ paint y∈palette
  have grow (T : Finset X) (dis : Disjoint old T) : ∃ h : X → C,
      (∀ x ∈ old, h x=paint x) ∧ (∀ x ∈ T, h x∈palette) ∧
        ∀ x ∈ old∪T, ∀ y ∈ old∪T, K.Adj x y → h x≠h y := by
    induction T using Finset.induction_on with
    | empty => exact ⟨paint,fun _ _ => rfl,by simp,by simpa using proper⟩
    | insert v T missing ih =>
      have free : v∉old := fun hv => disjoint_left.mp dis hv (mem_insert_self ..)
      obtain ⟨h,keep,valid,ok⟩ := ih (dis.mono_right (subset_insert ..))
      let used := ((K.neighborFinset v).filter active).image h
      have less : used.card < palette.card := card_image_le.trans_lt (room v free)
      obtain ⟨c,present,avail⟩ : ∃ c ∈ palette, c ∉ used := by
        by_contra! cover
        exact (not_le_of_gt less) (card_le_card cover)
      let next (w : X) := if w=v then c else h w
      have avoid (w : X) (adj : K.Adj v w) (_mem : w∈old∪T) : h w≠c := by
        intro wrong
        have elig : active w := by
          by_cases wo : w∈old
          · exact Or.inr (keep w wo ▸ wrong ▸ present)
          · exact Or.inl wo
        exact avail (wrong ▸ mem_image_of_mem h (mem_filter.mpr ⟨(K.mem_neighborFinset v w).mpr adj,elig⟩))
      have other {x} (seen : x∈old∪insert v T) (neq : x≠v) : x∈old∪T := by simpa [neq] using seen
      refine ⟨next,fun w hw => by simp [next,ne_of_mem_of_not_mem hw free,keep w hw],?_,?_⟩
      · intro w hw
        by_cases eq : w=v
        · simpa [eq,next] using present
        · simpa [next,eq] using valid w (mem_of_mem_insert_of_ne hw eq)
      · intro x hx y hy adj
        by_cases eqx : x=v
        · subst x
          have neq := adj.ne.symm
          simpa [next,neq] using (avoid y adj (other hy neq)).symm
        by_cases eqy : y=v
        · subst y
          simpa [next,eqx] using avoid x adj.symm (other hx eqx)
        · simpa [next,eqx,eqy] using ok x (other hx eqx) y (other hy eqy) adj
  obtain ⟨h,keep,valid,ok⟩ := grow oldᶜ disjoint_compl_right
  exact ⟨Coloring.mk h (fun {x y} adj => ok x (by simp) y (by simp) adj),keep,
    fun _ out => valid _ (mem_compl.mpr out)⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

private noncomputable def liftColor (H J : SimpleGraph V) {C : Type*} (default : C)
    (f : H.lineGraph.Coloring C) (e : J.edgeSet) : C :=
  if he : e.val∈H.edgeSet then f ⟨e.val,he⟩ else default

/-- Restore a family of graph edges while keeping every old edge colour.
The admissible-neighbour count ignores old edges of unselected colours. -/
theorem selected_edges (H J : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel J.Adj]
    (sub : H ≤ J) (f : H.lineGraph.Coloring (Fin d)) (palette : Finset (Fin d)) (hd : 0<d)
    (room : ∀ e : J.edgeSet, e.val∉H.edgeSet →
      ((J.lineGraph.neighborFinset e).filter fun w =>
        ∀ hw : w.val∈H.edgeSet, f ⟨w.val,hw⟩ ∈ palette).card < palette.card) :
    ∃ g : J.lineGraph.Coloring (Fin d),
      (∀ e : H.edgeSet, g ⟨e.val,edgeSet_mono sub e.property⟩=f e) ∧
      ∀ e : J.edgeSet, e.val ∉ H.edgeSet → g e∈palette := by
  let old := univ.filter (fun e : J.edgeSet => e.val∈H.edgeSet)
  let base := liftColor H J (⟨0,hd⟩ : Fin d) f
  have valid : ∀ x∈old, ∀ y∈old, J.lineGraph.Adj x y → base x≠base y := by
    intro x hx y hy adj
    obtain ⟨ne,v,vx,vy⟩ := lineGraph_adj_iff_exists.mp adj
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy).2
    have edge : H.lineGraph.Adj ⟨x.val,a⟩ ⟨y.val,b⟩ :=
      lineGraph_adj_iff_exists.mpr ⟨fun eq => ne (Subtype.ext (congrArg (fun z : H.edgeSet => z.val) eq)),v,vx,vy⟩
    simpa [base,liftColor,a,b] using f.valid edge
  obtain ⟨g,keep,legal⟩ := extend_selected J.lineGraph old base palette valid (fun e he => by
    have no : e.val∉H.edgeSet := by simpa [old] using he
    apply lt_of_le_of_lt (card_le_card ?_) (room e no)
    intro w hw
    obtain ⟨near,used⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨near,fun mem => ?_⟩
    have inside : w∈old := mem_filter.mpr ⟨mem_univ _,mem⟩
    simpa [base,liftColor,mem] using used.resolve_left (not_not.mpr inside))
  refine ⟨g,fun e => ?_,fun e no => legal e (by simpa [old] using no)⟩
  rw [keep _ (mem_filter.mpr ⟨mem_univ _,e.property⟩)]
  simp [base,liftColor,e.property]

private theorem private_line_degree (J : SimpleGraph V) [DecidableRel J.Adj] (e : J.edgeSet)
    {u v : V} (edge : e.val=s(u,v)) (leaf : J.degree v=1) :
    J.lineGraph.degree e < J.degree u := by
  have hu : e.val∈J.incidenceFinset u := mem_incidenceFinset.mpr ⟨e.property,edge ▸ Sym2.mem_mk_left ..⟩
  have hv : e.val∈J.incidenceFinset v := mem_incidenceFinset.mpr ⟨e.property,edge ▸ Sym2.mem_mk_right ..⟩
  have one : (J.incidenceFinset v).card ≤ 1 := by rw [card_incidenceFinset_eq_degree,leaf]
  let S := (J.incidenceFinset u).erase e.val
  have mem (f : J.lineGraph.neighborSet e) : f.val.val∈S := by
    obtain ⟨ne,z,ze,zf⟩ := lineGraph_adj_iff_exists.mp f.property
    have diff : f.val.val≠e.val := fun eq => ne (Subtype.ext eq.symm)
    refine mem_erase.mpr ⟨diff,?_⟩
    rw [edge] at ze
    rcases Sym2.mem_iff.mp ze with rfl|rfl
    · exact mem_incidenceFinset.mpr ⟨f.val.property,zf⟩
    · exact (diff (card_le_one.mp one _ (mem_incidenceFinset.mpr ⟨f.val.property,zf⟩) _ hv)).elim
  let m (f : J.lineGraph.neighborSet e) : S := ⟨f.val.val,mem f⟩
  have inj : Function.Injective m := fun _ _ eq => Subtype.ext (Subtype.ext (congrArg (fun z : S => z.val) eq))
  have upper := Fintype.card_le_of_injective m inj
  have pos := card_pos.mpr ⟨e.val,hu⟩
  rw [J.lineGraph.card_neighborSet_eq_degree,Fintype.card_coe] at upper
  change J.lineGraph.degree e≤((J.incidenceFinset u).erase e.val).card at upper
  rw [card_erase_of_mem hu,card_incidenceFinset_eq_degree] at upper
  rw [card_incidenceFinset_eq_degree] at pos
  omega

/-- After the small internal links are restored, all remaining internal
edges have a private leaf. They can be filled using exactly the colours
still missing at the hubs; every old edge keeps its colour. -/
theorem private_stars (H J : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel J.Adj]
    (sub : H≤J) (f : H.lineGraph.Coloring (Fin d)) (hd : 0<d)
    (stars : ∀ e : J.edgeSet, e.val∉H.edgeSet → ∃ u v, e.val=s(u,v) ∧ J.degree u≤d ∧ J.degree v=1) :
    ∃ g : J.lineGraph.Coloring (Fin d), ∀ e : H.edgeSet, g ⟨e.val,edgeSet_mono sub e.property⟩=f e := by
  obtain ⟨g,keep,_⟩ := selected_edges H J sub f univ hd (fun e he => by
    obtain ⟨u,v,edge,bound,leaf⟩ := stars e he
    have deg := (private_line_degree J e edge leaf).trans_le bound
    simpa [card_neighborFinset_eq_degree] using deg)
  exact ⟨g,keep⟩

end Overfull.BoundaryInternal
