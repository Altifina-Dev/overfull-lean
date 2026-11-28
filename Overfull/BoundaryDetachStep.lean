import Overfull.BoundaryDetach
import Overfull.BoundaryHallPermutation

/-! Installing a whole reserved link on its original neighbours. -/

namespace Overfull.BoundaryDetach.Plan

open Finset SimpleGraph KempeSelection PaletteBounds
open scoped Classical

private theorem extend_perm {A E : Type*} (m : A ↪ E) (π : Equiv.Perm A) :
    ∃ ρ : Equiv.Perm E, (∀ a,ρ (m a)=m (π a)) ∧ (∀ e,(¬∃ a,m a=e) → ρ e=e) := by
  classical
  let step (p : Equiv.Perm A) (e : E) := if h : ∃ a,m a=e then m (p h.choose) else e
  have on (p : Equiv.Perm A) (a : A) : step p (m a)=m (p a) := by
    have h : ∃ b,m b=m a := ⟨a,rfl⟩
    simp only [step,h,dite_true,m.injective h.choose_spec]
  have off (p : Equiv.Perm A) (e : E) (none : ¬∃ a,m a=e) : step p e=e := by simp [step,none]
  have inverse (p : Equiv.Perm A) (e : E) : step p.symm (step p e)=e := by
    by_cases h : ∃ a,m a=e
    · obtain ⟨a,rfl⟩ := h
      simp [on]
    · rw [off p e h,off p.symm e h]
  exact ⟨⟨step π,step π.symm,inverse π,inverse π.symm⟩,on π,off π⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj]
    (D : BoundaryDetach.Plan J) {d : ℕ}

def groupEmbedding (A : Finset D.edges) : A ↪ J.edgeSet :=
  (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)

omit [DecidableRel J.Adj] in
/-- Reattach the links in the given batch, all sharing one hub and using
different original neighbours. Every held colour occurs exactly once,
every other edge keeps its colour, and the new assignment is proper. -/
theorem install (R A : Finset D.edges) (sub : A⊆R) (hub : V) (same : ∀ a : A,D.hub a.val=hub)
    (distinct : Function.Injective (fun a : A => D.tip a.val))
    (f : (D.graph R).lineGraph.Coloring (Fin d)) {α : ℝ}
    (threshold : 5≤α*d) (large : 8*α*d≤(A.card:ℝ))
    (degree : ∀ a : A,((D.graph R).degree (.inl (D.tip a.val)):ℝ)≤α*d)
    (classes : ∀ c,((colorClass f c).card:ℝ)≤α*d+5) :
    ∃ (g : (D.graph (R\A)).lineGraph.Coloring (Fin d)) (π : Equiv.Perm A) (ρ : Equiv.Perm J.edgeSet),
      (∀ a,ρ (D.groupEmbedding A a)=D.groupEmbedding A (π a)) ∧
      (∀ e,(¬∃ a,D.groupEmbedding A a=e) → ρ e=e) ∧
      ∀ e, g (D.edgeEquiv (R\A) e)=f (D.edgeEquiv R (ρ e)) := by
  classical
  let m := D.groupEmbedding A
  let older := D.edgeEquiv R
  let newer := D.edgeEquiv (R\A)
  have oldStar (a : A) : (older (m a)).val=s(Sum.inl hub,Sum.inr a.val) := by
    change D.physical R a.val.val=_
    simp only [physical,a.val.property,dite_true,sub a.property,ite_true,same a]
  have newStar (a : A) : (newer (m a)).val=s(Sum.inl hub,Sum.inl (D.tip a.val)) := by
    change D.physical (R\A) a.val.val=_
    simp only [physical,a.val.property,dite_true,mem_sdiff,a.property,not_true_eq_false,and_false,ite_false,
      D.ends a.val,same a]
    rfl
  have fixed (e : J.edgeSet) (unmoved : ¬∃ a,m a=e) : (newer e).val=(older e).val := by
    by_cases h : e∈D.edges
    · have absent : (⟨e,h⟩ : D.edges)∉A := fun ha => unmoved ⟨⟨⟨e,h⟩,ha⟩,rfl⟩
      simp [newer,older,edge_val,physical,h,absent]
    · simp [newer,older,edge_val,physical,h]
  let tip : A ↪ D.Vertex := ⟨fun a => .inl (D.tip a.val),fun _ _ eq => distinct (Sum.inl.inj eq)⟩
  let res (a : A) := f (older (m a))
  have inject : Function.Injective res := by
    intro a b eq
    by_contra ne
    have conflict : (D.graph R).lineGraph.Adj (older (m a)) (older (m b)) := lineGraph_adj_iff_exists.mpr
      ⟨fun h => ne (m.injective (older.injective h)),Sum.inl hub,oldStar a ▸ Sym2.mem_mk_left ..,
        oldStar b ▸ Sym2.mem_mk_left ..⟩
    exact f.valid conflict eq
  obtain ⟨π,free⟩ := hall_permutation f tip ⟨res,inject⟩ threshold (by simpa using large) degree classes
  obtain ⟨ρ,on,off⟩ := extend_perm m π
  let source (e : J.edgeSet) := older (ρ e)
  have collision {a b : J.edgeSet} (ne : a≠b) (v : D.Vertex) (ha : v∈(source a).val) (hb : v∈(source b).val) :
      f (source a)≠f (source b) :=
    f.valid (lineGraph_adj_iff_exists.mpr ⟨fun h => ne (ρ.injective (older.injective h)),v,ha,hb⟩)
  have unmoved (e : J.edgeSet) (out : ¬∃ a,m a=e) : (newer e).val=(source e).val := by
    simpa only [source,off e out] using fixed e out
  have atHub (e : J.edgeSet) (here : Sum.inl hub∈(newer e).val) : Sum.inl hub∈(source e).val := by
    by_cases h : ∃ a,m a=e
    · obtain ⟨a,rfl⟩ := h
      simp only [source,on,oldStar,Sym2.mem_iff,true_or]
    · exact unmoved e h ▸ here
  have single (a : A) (b : J.edgeSet) (out : ¬∃ z,m z=b)
      (hb : Sum.inl (D.tip a.val)∈(newer b).val) : f (source (m a))≠f (source b) := by
    intro eq
    apply free a
    refine ⟨source b,unmoved b out ▸ hb,?_⟩
    exact eq.symm.trans (by change f (older (ρ (m a)))=f (older (m (π a))); rw [on])
  have ok {e b : J.edgeSet} (ne : e≠b) (v : D.Vertex) (ve : v∈(newer e).val) (vb : v∈(newer b).val) :
      f (source e)≠f (source b) := by
    by_cases vh : v=Sum.inl hub
    · subst v
      exact collision ne _ (atHub _ ve) (atHub _ vb)
    by_cases ea : ∃ a,m a=e
    · obtain ⟨a,rfl⟩ := ea
      rw [newStar] at ve
      have vt := (Sym2.mem_iff.mp ve).resolve_left vh
      by_cases bn : ∃ z,m z=b
      · obtain ⟨z,rfl⟩ := bn
        rw [newStar] at vb
        have zz := (Sym2.mem_iff.mp vb).resolve_left vh
        exact False.elim (ne (congrArg m (distinct (Sum.inl.inj (vt.symm.trans zz)))))
      · exact single a b bn (vt ▸ vb)
    · by_cases bn : ∃ z,m z=b
      · obtain ⟨z,rfl⟩ := bn
        rw [newStar] at vb
        have vt := (Sym2.mem_iff.mp vb).resolve_left vh
        exact (single z e ea (vt ▸ ve)).symm
      · exact collision ne v (unmoved e ea ▸ ve) (unmoved b bn ▸ vb)
  let g : (D.graph (R\A)).lineGraph.Coloring (Fin d) := Coloring.mk (fun e => f (source (newer.symm e))) (by
    intro e b adj
    obtain ⟨ne,v,ve,vb⟩ := lineGraph_adj_iff_exists.mp adj
    exact ok (fun eq => ne (newer.symm.injective eq)) v (by simpa only [Equiv.apply_symm_apply] using ve)
      (by simpa only [Equiv.apply_symm_apply] using vb))
  exact ⟨g,π,ρ,on,off,fun e => congrArg (fun t => f (source t)) (newer.symm_apply_apply e)⟩

end Overfull.BoundaryDetach.Plan
