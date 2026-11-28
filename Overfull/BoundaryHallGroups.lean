import Overfull.BoundaryLargePlan
import Overfull.BoundaryDetachStep
import Overfull.BoundaryDetachParity

/-! The batch for an original hub and part contains all neighbours of the
corresponding large link. Restoring it preserves every per-colour part
coverage and the cardinality of every colour class. -/

namespace Overfull.BoundaryDetach

open Finset SimpleGraph BoundaryRecords BoundaryStars PaletteBounds
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj]
    {d : ℕ} (part : V → Option (Fin 5)) {α : ℝ}

namespace Plan

noncomputable def group (D : Plan J) (k : V × Option (Fin 5)) : Finset D.edges :=
  univ.filter fun e => (D.hub e,part (D.tip e))=k

noncomputable def active (D : Plan J) (T : Finset (V × Option (Fin 5))) : Finset D.edges :=
  univ.filter fun e => (D.hub e,part (D.tip e))∈T

omit [Fintype V] [DecidableRel J.Adj] in
theorem group_hub (D : Plan J) (k : V × Option (Fin 5)) (a : D.group part k) : D.hub a.val=k.1 :=
  congrArg Prod.fst (mem_filter.mp a.property).2

omit [Fintype V] [DecidableRel J.Adj] in
theorem group_tag (D : Plan J) (k : V × Option (Fin 5)) (a : D.group part k) : part (D.tip a.val)=k.2 :=
  congrArg Prod.snd (mem_filter.mp a.property).2

omit [Fintype V] [DecidableRel J.Adj] in
theorem group_distinct (D : Plan J) (k : V × Option (Fin 5)) :
    Function.Injective (fun a : D.group part k => D.tip a.val) := by
  intro a b h
  change D.tip a.val=D.tip b.val at h
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  rw [D.ends a.val,D.ends b.val,D.group_hub part k a,D.group_hub part k b,h]

theorem class_sum (D : Plan J) (R : Finset D.edges) (f : (D.graph R).lineGraph.Coloring (Fin d)) (c : Fin d) :
    (colorClass f c).card=∑ e : J.edgeSet, if f (D.edgeEquiv R e)=c then 1 else 0 := by
  classical
  rw [colorClass,card_filter]
  exact (Equiv.sum_comp (D.edgeEquiv R) _).symm

omit [Fintype V] [DecidableRel J.Adj] in
/-- The profile of an original edge on the original label classes is constant
through a whole group. -/
private theorem part_weight (D : Plan J) (k : V × Option (Fin 5)) (a : D.group part k) (i : Fin 5) :
    (((D.groupEmbedding _ a).val.toFinset).filter (fun v => part v=some i)).card =
    (if part k.1=some i then 1 else 0)+(if k.2=some i then 1 else 0) := by
  have adj : J.Adj (D.hub a.val) (D.tip a.val) := by
    change s(D.hub a.val,D.tip a.val)∈J.edgeSet
    rw [←D.ends a.val]
    exact a.val.val.property
  have ne := adj.ne
  change (a.val.val.val.toFinset.filter _).card=_
  rw [D.ends a.val,Sym2.toFinset_mk_eq,card_filter,sum_insert (by simpa using ne),sum_singleton]
  simp only [D.group_hub part k a,D.group_tag part k a]

theorem install_statistics (D : Plan J) (R : Finset D.edges) (k : V × Option (Fin 5))
    (sub : D.group part k⊆R) (f : (D.graph R).lineGraph.Coloring (Fin d))
    (threshold : 5≤α*d) (large : 8*α*d≤((D.group part k).card:ℝ))
    (degree : ∀ a : D.group part k,((D.graph R).degree (.inl (D.tip a.val)):ℝ)≤α*d)
    (classes : ∀ c,((colorClass f c).card:ℝ)≤α*d+5) :
    ∃ g : (D.graph (R\D.group part k)).lineGraph.Coloring (Fin d),
      (∀ c,(colorClass g c).card=(colorClass f c).card) ∧
      ∀ i c, covered g (Function.Embedding.refl _) (D.pull (univ.filter (fun v => part v=some i))) c =
        covered f (Function.Embedding.refl _) (D.pull (univ.filter (fun v => part v=some i))) c := by
  classical
  let A := D.group part k
  obtain ⟨g,π,ρ,on,off,paint⟩ := D.install R A sub k.1 (D.group_hub part k) (D.group_distinct part k)
    f threshold large degree classes
  refine ⟨g,?_,?_⟩
  · intro c
    rw [D.class_sum,D.class_sum]
    simp only [paint]
    exact Equiv.sum_comp ρ (fun e : J.edgeSet => if f (D.edgeEquiv R e)=c then (1:ℕ) else 0)
  · intro i c
    let S := univ.filter (fun v => part v=some i)
    let weight (e : J.edgeSet) := (e.val.toFinset.filter fun v => v∈S).card
    have unchanged (e : J.edgeSet) : weight e=weight (ρ e) := by
      by_cases h : ∃ a,D.groupEmbedding A a=e
      · obtain ⟨a,rfl⟩ := h
        rw [on]
        simpa only [weight,S,mem_filter,mem_univ,true_and] using
          (D.part_weight part k a i).trans (D.part_weight part k (π a) i).symm
      · rw [off e h]
    rw [D.covered_pull_sum,D.covered_pull_sum]
    change (∑ e : J.edgeSet,if g (D.edgeEquiv _ e)=c then weight e else 0)=_
    calc
      _ = ∑ e : J.edgeSet,if f (D.edgeEquiv R (ρ e))=c then weight (ρ e) else 0 :=
        sum_congr rfl (fun e _ => by rw [paint,unchanged e])
      _ = _ := Equiv.sum_comp ρ (fun e : J.edgeSet => if f (D.edgeEquiv R e)=c then weight e else 0)

end Plan

/-- Each nonempty group in the plan for large links has at least 8αd
different original neighbours. -/
theorem group_large (k : V × Option (Fin 5)) :
    let D := largePlan J d part α
    (D.group part k).Nonempty → 8*α*d ≤ ((D.group part k).card:ℝ) := by
  classical
  intro D existsEdge
  obtain ⟨a,ha⟩ := existsEdge
  let z : D.group part k := ⟨a,ha⟩
  obtain ⟨hubTag,i,tipTag,big⟩ := largePlan_roles J d part α a
  have hub : D.hub a=k.1 := D.group_hub part k z
  have target : k.2=some i := (D.group_tag part k z).symm.trans tipTag
  rw [hub] at hubTag big
  have cover : link J part k.1 i ⊆ (D.group part k).image D.tip := by
    intro v hv
    obtain ⟨near,vi⟩ := mem_filter.mp hv
    let e : J.edgeSet := ⟨s(k.1,v),(J.mem_neighborFinset ..).mp near⟩
    have chosen : e∈D.edges := mem_filter.mpr ⟨mem_univ _,k.1,v,i,hubTag,vi,big,rfl⟩
    let p : D.edges := ⟨e,chosen⟩
    have ends : s(k.1,v)=s(D.hub p,D.tip p) := D.ends p
    rcases Sym2.eq_iff.mp ends with ⟨h,t⟩|⟨h,t⟩
    · refine mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,Prod.ext h.symm ?_⟩,t.symm⟩
      exact (congrArg part t.symm).trans (vi.trans target.symm)
    · have pHub := (largePlan_roles J d part α p).1
      have eq : (none : Option (Fin 5))=some i := pHub.symm.trans ((congrArg part t.symm).trans vi)
      cases eq
  exact big.trans (by exact_mod_cast (card_le_card cover).trans card_image_le)

end Overfull.BoundaryDetach
