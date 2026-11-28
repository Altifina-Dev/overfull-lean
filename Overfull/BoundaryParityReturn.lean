import Overfull.BoundaryInitialLabels

/-! Reading the required even sets of missing colours off the padded labels. -/

namespace Overfull.BoundaryApplication
open Finset SimpleGraph BoundaryParity PaletteBounds
open scoped Classical

variable {n d k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (part : Fin n → Option (Fin k))

theorem even_missing_of_label_targets (hk : k≤4)
    (f : (boundaryGraph G d part).lineGraph.Coloring (Fin d))
    (correct : ∀ i c,
      (covered f (Function.Embedding.refl _) (labelSet G part hk i) c:Bit)=labelTarget part i) :
    ∀ i c, Even (univ.filter fun v => part v=some i ∧ c∈missingAt f (.inl v)).card := by
  classical
  intro i c
  let S := univ.filter fun v => part v=some i
  have bit := correct (partLabel hk i) c
  rw [set_core,target_core] at bit
  have actual := congrArg ZMod.val bit
  simp only [ZMod.val_natCast] at actual
  have matchCount :
      covered f Function.Embedding.inl S c =
        covered f (Function.Embedding.refl _) (S.map Function.Embedding.inl) c := by
    simp [covered,filter_map]
  have parity : covered f Function.Embedding.inl S c % 2=S.card%2 := matchCount ▸ actual
  have even := even_requests_of_parity f Function.Embedding.inl S c parity
  have free (v : Fin n) : c∈missingColors _ f (.inl v) ↔ c∈missingAt f (.inl v) := by
    rw [mem_missingColors]
    simp [missingAt]
  simpa [CoreShape.requests,S,filter_filter,free] using even

end Overfull.BoundaryApplication
