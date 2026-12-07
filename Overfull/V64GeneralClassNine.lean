import Overfull.V64GeneralClassCompression

/-! Translate the order-nine classification of a prescribed contraction
back to the Petersen quotient predicate on the original physical copies. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E F W : Type*} [Fintype E] [Fintype F] {G : Overfull.V64.Multigraph V E}
variable {R : Overfull.V64.Multigraph PetersenVertex F}

theorem PetersenQuotient.of_named_contraction {U : Finset V} {k : ℕ} {X : Fin k → Finset V}
    (π : U → W) (l : Fin k ↪ W) (blocks : ∀ i, originalVertices U (vertexFiber π (l i)) = X i)
    (single : ∀ w, w ∉ Set.range l → ∃ v, vertexFiber π w = {v})
    (z : PetersenVertex) (ι : W ≃ {v // v ≠ z})
    (pairs : ∀ a b, ((G.inducedOn U).contract π).multiplicity a b = R.multiplicity (ι a).val (ι b).val) :
    G.PetersenQuotient U X R (some z) := by
  classical
  let f (w : W) := (ι w).val
  have inj : Function.Injective f := fun _ _ h => ι.injective (Subtype.ext h)
  let π' (v : U) := f (π v)
  let labels : Fin k ↪ PetersenVertex := ⟨fun i => f (l i),inj.comp l.injective⟩
  have fiber (w : W) : vertexFiber π' (f w) = vertexFiber π w := by
    ext v
    simp [π',inj.eq_iff]
  refine ⟨π',labels,?_,?_,?_⟩
  · intro i
    refine ⟨fun eq => (ι (l i)).property (Option.some.inj eq),?_⟩
    rw [← blocks i,← fiber,originalVertices_fiber]
    ext v
    simp [labels]
  · intro u hu
    by_cases atZ : u = z
    · subst u
      rw [ite_eq_left rfl]
      apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr fun v h => (ι (π v)).property (mem_filter.mp h).2
    · rw [ite_eq_right (fun eq => atZ (Option.some.inj eq))]
      let w := ι.symm ⟨u,atZ⟩
      have hw : f w = u := congrArg Subtype.val (ι.apply_symm_apply ⟨u,atZ⟩)
      have away : w ∉ Set.range l := by
        rintro ⟨i,hi⟩
        exact hu ⟨i,(congrArg f hi).trans hw⟩
      obtain ⟨v,hv⟩ := single w away
      have full : vertexFiber π' u = {v} := by rw [← hw,fiber,hv]
      apply card_eq_one.mpr
      refine ⟨v,?_⟩
      convert full using 1
      ext a
      simp
  · intro u v ne uz vz
    let a := ι.symm ⟨u,fun eq => uz (congrArg some eq)⟩
    let b := ι.symm ⟨v,fun eq => vz (congrArg some eq)⟩
    have hu : f a = u := congrArg Subtype.val (ι.apply_symm_apply _)
    have hv : f b = v := congrArg Subtype.val (ι.apply_symm_apply _)
    have ab : a ≠ b := fun eq => ne (hu.symm.trans ((congrArg f eq).trans hv))
    rw [← hu,← hv]
    trans (G.quotientBundle U π a b).card
    · apply congrArg card
      ext e
      simp only [quotientBundle,mem_filter,Prod.mk.injEq,π',inj.eq_iff]
    · exact (G.multiplicity_contract_inducedOn U π ab).symm.trans (pairs a b)

end Overfull.V64.Multigraph
