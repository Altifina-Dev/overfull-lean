import Overfull.FiveTargetPairs
import Overfull.FiveOriginalShores
import Overfull.BoundaryDetachedData

/-! With no paired odd labels, the four original exceptional counts
and core sizes have even sum. Detaching ordinary ports creates no
new exceptional vertex. -/

namespace Overfull.BoundaryCrossing

open Finset SimpleGraph FiveCorners ContractCircuit BoundaryApplication BoundaryDetach
open scoped Classical
open private exception_unique from Overfull.BoundaryDetachedData

variable {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (part : Fin n→Option (Fin 4))

theorem core_target {α : ℝ} (component : L→L) (inject : Function.Injective component) :
    let tag := initialLabel G (d:=d) part (by decide)
    let H := boundaryGraph G d part
    let D := largePlan H d tag α
    ∀ (lab : D.Vertex→L) (i : Fin 4),
      let base (x : LabelVertices G d) := lab (.inl x)
      target (tag ∘ D.parent) component lab (labelTarget part) (atLabel (component (partLabel (by decide) i)))=
        (origExceptional G part component base i).card+labelTarget part (partLabel (by decide) i) := by
  classical
  intro tag H D lab i base
  let c := partLabel (by decide) i
  let q := component c
  let e := Function.Embedding.inl.trans (Function.Embedding.inl :
    LabelVertices G d ↪ D.Vertex)
  have sets : exceptions (tag ∘ D.parent) lab (atLabel q)=(origExceptional G part component base i).map e := by
    ext x
    constructor
    · intro hx
      obtain ⟨side,untagged⟩ := mem_filter.mp hx
      have old : tag (D.parent x)=none := untagged
      have orig := exception_unique (J:=H) (d:=d) (α:=α) tag x old
      obtain ⟨v,both⟩ : ∃ v : Fin n,D.parent x=Sum.inl v ∧ part v=none := by
        cases h : D.parent x with
        | inr l => change initialLabel G part (by decide) (D.parent x)=none at old; simp [h,initialLabel] at old
        | inl v =>
          refine ⟨v,rfl,?_⟩
          change initialLabel G part (by decide) (D.parent x)=none at old
          simpa [h,initialLabel] using old
      have same : x=e v := by rw [orig,both.1]; rfl
      have label : lab x=q := by simpa [portion,atLabel] using side
      have atCore : lab (e v)=q := (congrArg lab same).symm.trans label
      exact mem_map.mpr ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,atCore⟩,both.2⟩,same.symm⟩
    · rintro hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
      obtain ⟨here,untagged⟩ := mem_filter.mp hv
      have r : lab (e v)=q := (mem_filter.mp here).2
      exact mem_filter.mpr ⟨by simpa [portion,atLabel] using r,
        by change (part v).map (partLabel (by decide))=none; rw [untagged]; rfl⟩
  have group : groups component (atLabel q)={c} := by
    ext a
    simp [groups,atLabel,q,inject.eq_iff]
  unfold target
  rw [sets,card_map,group,sum_singleton]

end Overfull.BoundaryCrossing
