import Overfull.V64ReplacementShores
import Overfull.V64AttachmentBoundsCounts

/-! A labeled quotient persists when a singleton fiber is expanded by
a factorizable block. All old inter-fiber labels survive exactly once. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E W F I : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]
variable (R : Overfull.V64.Multigraph V E) (L : Overfull.V64.Multigraph W F)
variable (v : V) (z : W) (pair : R.incidentEdges v ≃ L.incidentEdges z) (π : V → I)

theorem projection_fiber_replacement {a : I} (away : π v ≠ a) :
    vertexFiber (π ∘ replacementProjection v z) a = replacementLiftsSet v z (vertexFiber π a) := by
  ext x
  cases x <;> simp [Function.comp_def,replacementProjection,away]

theorem projection_fiber_inserted (single : vertexFiber π (π v) = {v}) :
    vertexFiber (π ∘ replacementProjection v z) (π v) = replacementBlock v z := by
  ext x
  cases x with
  | inl x =>
    have ne : π x.val ≠ π v := by
      intro eq
      have inside : x.val ∈ vertexFiber π (π v) := mem_vertexFiber.mpr eq
      exact x.property (mem_singleton.mp (single ▸ inside))
    simp [Function.comp_def,replacementProjection,ne]
  | inr y => simp [Function.comp_def,replacementProjection]

theorem edgesBetween_projection_replaced {a b : I} (ab : a ≠ b) :
    let ψ := π ∘ replacementProjection v z
    ((R.replaceVertex L v z pair).edgesBetween (vertexFiber ψ a) (vertexFiber ψ b)).card =
      (R.edgesBetween (vertexFiber π a) (vertexFiber π b)).card := by
  classical
  intro ψ
  let H := R.replaceVertex L v z pair
  have eq : H.edgesBetween (vertexFiber ψ a) (vertexFiber ψ b) =
      (R.edgesBetween (vertexFiber π a) (vertexFiber π b)).map .inl := by
    ext e
    cases e with
    | inl e =>
      have old := R.project_old_ends L v z pair e
      have fst := congrArg Prod.fst old
      have snd := congrArg Prod.snd old
      simp only [Prod.map_fst,Prod.map_snd] at fst snd
      simp only [mem_edgesBetween,mem_vertexFiber,ψ,Function.comp_apply,H,fst,snd,mem_map,
        Function.Embedding.inl_apply,Sum.inl.injEq,exists_eq_right]
    | inr e =>
      have notBoth : ¬ (π v = a ∧ π v = b) := fun h => ab (h.1.symm.trans h.2)
      have notRev : ¬ (π v = b ∧ π v = a) := fun h => notBoth h.symm
      simp [mem_edgesBetween,ψ,H,replaceVertex,replacementProjection,notBoth,notRev]
  exact (congrArg card eq).trans (card_map _)

end Overfull.V64.Multigraph
