import Overfull.V64CriticalFactorSplice

/-! A cover on the quotient and complete covers of its fibers give
an indexed cover of all physical copies of the original graph. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E W I : Type*} [Fintype V] [Fintype E] [Fintype W] [Fintype I] (G : Multigraph V E) (π : V → W)
local notation "B" => vertexFiber π

theorem splice_factor_cover (d : ℕ) (size : Fintype.card I = d) (C : I → Finset (G.SurvivingEdge π))
    (crossing : ∀ e, ∃ t, e ∈ C t)
    (localCovers : ∀ w : W, ∃ A : I → Finset (G.inducedEdges (B w)), (∀ e, ∃ t, e ∈ A t) ∧
      ∀ t (v : B w), ((G.selectedBoundary π (C t) w).filter fun b => G.Incident v.val b.val).card +
        ((G.inducedOn (B w)).onEdges (A t)).degree v = 2) :
    ∃ T : Fin d → Finset E, (∀ t, G.SpanningTwoFactor (T t)) ∧ ∀ e, ∃ t, e ∈ T t := by
  choose A covers deg using localCovers
  let num := Fintype.equivFinOfCardEq size
  let F (t : I) := G.factorSplice π (C t) (fun w => A w t)
  refine ⟨fun i => F (num.symm i),?_,?_⟩
  · intro i v
    rw [show (G.onEdges (F (num.symm i))).degree v = _ from G.degree_factorSplice π _ _ v,
      G.crossingDegree_at]
    exact deg (π v) (num.symm i) ⟨v,mem_vertexFiber.mpr rfl⟩
  · intro e
    suffices h : ∃ t : I, e ∈ F t by
      obtain ⟨t,ht⟩ := h
      exact ⟨num t,by simpa using ht⟩
    by_cases ne : π (G.ends e).1 ≠ π (G.ends e).2
    · obtain ⟨t,ht⟩ := crossing ⟨e,ne⟩
      exact ⟨t,mem_union_left _ (mem_image.mpr ⟨⟨e,ne⟩,ht,rfl⟩)⟩
    · let w := π (G.ends e).1
      have inside : e ∈ G.inducedEdges (B w) :=
        G.mem_inducedEdges.mpr ⟨mem_vertexFiber.mpr rfl,mem_vertexFiber.mpr (not_ne_iff.mp ne).symm⟩
      obtain ⟨t,ht⟩ := covers w ⟨e,inside⟩
      exact ⟨t,mem_union_right _ (mem_biUnion.mpr ⟨w,mem_univ _,mem_image.mpr ⟨⟨e,inside⟩,ht,rfl⟩⟩)⟩

end Overfull.V64.Multigraph
