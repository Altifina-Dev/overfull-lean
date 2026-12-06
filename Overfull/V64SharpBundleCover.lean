import Overfull.V64VertexReplacement

/-! Each replacement removes one member of a vertex cover for the bundles
of multiplicity greater than r. New bundles meeting the block have size at most r. -/

namespace Overfull.V64.SharpExpansion

open Finset Multigraph
open scoped Classical

variable {V E W F : Type*} [Fintype W] [Fintype E] [Fintype F]
variable (R : Multigraph V E) (L : Multigraph W F)

def CoversHeavy (r : ℕ) (X : Finset V) := ∀ u v, r < R.multiplicity u v → u ∈ X ∨ v ∈ X

private theorem swap_multiplicity {A B : Type*} [Fintype B] (G : Multigraph A B) (a b : A) :
    G.multiplicity a b = G.multiplicity b a := by
  unfold Multigraph.multiplicity
  congr 1
  ext e
  simp [Multigraph.parallelEdges,Multigraph.Joins,or_comm]

/-- Every large bundle of the replacement is still covered by one of the
old covering vertices other than the vertex replaced. -/
theorem cover_replaceVertex {r : ℕ} {X : Finset V} (cover : CoversHeavy R r X) (cap : L.MultiplicityLE r)
    {x : V} (hx : x ∈ X) (z : W) (pairing : R.incidentEdges x ≃ L.incidentEdges z) :
    ∃ Y, Y.card + 1 = X.card ∧ CoversHeavy (R.replaceVertex L x z pairing) r Y := by
  classical
  let toLeft (v : ↥(X.erase x)) : ReplacementVertex x z := .inl ⟨v.val,(mem_erase.mp v.property).1⟩
  let Y := univ.image toLeft
  have inj : Function.Injective toLeft := fun _ _ h => Subtype.ext (congrArg (replacementProjection x z) h)
  have contains (v : {a : V // a ≠ x}) (hv : v.val ∈ X) : Sum.inl v ∈ Y := by
    let a : ↥(X.erase x) := ⟨v.val,mem_erase.mpr ⟨v.property,hv⟩⟩
    exact mem_image.mpr ⟨a,mem_univ _,rfl⟩
  refine ⟨Y, ?_, ?_⟩
  · simp only [Y,card_image_of_injective _ inj,card_univ,Fintype.card_coe]
    exact card_erase_add_one hx
  · rintro (a | a) (b | b) heavy
    · rw [R.multiplicity_replaceVertex_left] at heavy
      exact (cover _ _ heavy).imp (contains a) (contains b)
    · exact (heavy.not_ge ((R.multiplicity_replaceVertex_cross L x z pairing a b).trans (cap _ _))).elim
    · rw [swap_multiplicity (R.replaceVertex L x z pairing) (.inr a) (.inl b)] at heavy
      exact (heavy.not_ge ((R.multiplicity_replaceVertex_cross L x z pairing b a).trans (cap _ _))).elim
    · rw [R.multiplicity_replaceVertex_right] at heavy
      exact (heavy.not_ge (cap _ _)).elim

end Overfull.V64.SharpExpansion
