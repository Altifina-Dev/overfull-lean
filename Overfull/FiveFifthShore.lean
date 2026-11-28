import Overfull.FiveCrossingGraph
import Overfull.FiveOriginalShores

/-! The fifth label of a physical five-label exception contains an
original vertex. Its mandatory repeated port has degree at least two,
which rules out every private leaf as that port's original parent. -/

namespace Overfull.BoundaryCrossing

open Finset SimpleGraph FiveActual FiveCorners ContractCircuit BoundaryApplication
open scoped Classical

variable {W : Type} [Fintype W] [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj] (lab : W→L)

theorem repeated_vertex {R : Finset (graph J lab).edgeSet} (X : Exceptional (system J lab) R) (i : L) :
    ∃ v : W, lab v=i ∧ 2≤J.degree v := by
  classical
  obtain ⟨p,e,f,_,_,ne,a,b⟩ := X.same_port (X.order.symm i)
  rw [X.order.apply_symm_apply] at a b
  have pe := (hits J lab e _).mp a
  have pf := (hits J lab f _).mp b
  have he : e.val∈J.incidenceFinset p := mem_incidenceFinset.mpr ⟨(original J lab e).property,pe.2⟩
  have hf : f.val∈J.incidenceFinset p := mem_incidenceFinset.mpr ⟨(original J lab f).property,pf.2⟩
  have pair : ({e.val,f.val}:Finset (Sym2 W))⊆J.incidenceFinset p :=
    insert_subset_iff.mpr ⟨he,singleton_subset_iff.mpr hf⟩
  have distinct : e.val≠f.val := fun eq=>ne (Subtype.ext eq)
  have lower := card_le_card pair
  rw [card_pair distinct,J.card_incidenceFinset_eq_degree] at lower
  exact ⟨p,pe.1.symm,lower⟩

theorem proper_four_shores {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (part : Fin n→Option (Fin 4)) (component : L→L) (separate : Function.Injective component)
    (base : LabelVertices G d→L) (parent : W→LabelVertices G d)
    (aligned : ∀ w,lab w=base (parent w))
    (degree : ∀ w, J.degree w≤(boundaryGraph G d part).degree (parent w))
    {R : Finset (graph J lab).edgeSet} (X : Exceptional (system J lab) R) :
    univ.biUnion (originalShore G component base) ≠ univ := by
  classical
  obtain ⟨w,atLeaf,high⟩ := repeated_vertex J lab X (component 4)
  have original : ∃ u : Fin n, parent w=.inl u := by
    cases h : parent w with
    | inl u => exact ⟨u,rfl⟩
    | inr p =>
      have e := degree w
      rw [h,attachPrivateLeaves_degree_leaf] at e
      omega
  obtain ⟨u,hu⟩ := original
  have fifth : base (.inl u)=component 4 := hu ▸ (aligned w).symm.trans atLeaf
  intro full
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp (show u∈univ.biUnion (originalShore G component base) from full ▸ mem_univ _)
  have same : component 4=component (partLabel (by decide) i) := fifth.symm.trans (mem_filter.mp hi).2
  have eq := congrArg Fin.val (separate same)
  change 4=i.val at eq
  omega

end Overfull.BoundaryCrossing
