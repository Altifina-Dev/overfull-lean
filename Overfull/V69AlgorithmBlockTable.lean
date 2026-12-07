import Overfull.V69AlgorithmWeights
import Overfull.V64OutsideExpansionRestrict

/-! Running the fixed-order coloring solver on a table of blocks.
The block table is formed by summing the original binary multiplicities.
An edge coloring descends through a family of disjoint tight odd blocks. -/

namespace Overfull.V69.Algorithm

open Finset Overfull.V64 Overfull.V64.Multigraph
open scoped Classical

variable {n a : ℕ} {E : Type*} [Fintype E] {G : Multigraph (Fin n) E}
variable {μ : Sym2 (Fin n) → ℕ} (weights : ∀ p, μ p = (G.bundle p).card)

theorem block_projection_of_disjoint (B : Fin a → Finset (Fin n))
    (apart : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    let U := univ.biUnion B
    ∃ π : U → Fin a, ∀ i, originalVertices U (vertexFiber π i) = B i := by
  classical
  intro U
  have someBlock (u : U) : ∃ i, u.val ∈ B i := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp u.property
    exact ⟨i,hi⟩
  let π (u : U) := (someBlock u).choose
  have iff (u : U) (i : Fin a) : π u = i ↔ u.val ∈ B i := by
    refine ⟨fun eq => eq ▸ (someBlock u).choose_spec,?_⟩
    intro h
    by_contra diff
    exact disjoint_left.mp (apart (π u) i diff) (someBlock u).choose_spec h
  refine ⟨π,?_⟩
  intro i
  ext u
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_map.mp h
    exact (iff _ i).mp (mem_vertexFiber.mp hv)
  · intro h
    have hu : u ∈ U := mem_biUnion.mpr ⟨i,mem_univ _,h⟩
    exact mem_map.mpr ⟨⟨u,hu⟩,mem_vertexFiber.mpr ((iff _ i).mpr h),rfl⟩

include weights
theorem blockTable_of_fibers (U : Finset (Fin n)) (π : U → Fin a) (B : Fin a → Finset (Fin n))
    (fiber : ∀ i, originalVertices U (vertexFiber π i) = B i) :
    ∀ q, blockTable μ B q = (((G.inducedOn U).contract π).bundle q).card := by
  let H := G.inducedOn U
  intro q
  induction q using Sym2.inductionOn with
  | _ i j =>
    change (if i = j then 0 else weightBetween μ (B i) (B j)) = _
    rw [(H.contract π).bundle_mk]
    change _ = (H.contract π).multiplicity i j
    by_cases ne : i = j
    · simp [ne,Multigraph.multiplicity_self]
    · rw [ite_eq_right ne]
      trans (H.edgesBetween (vertexFiber π i) (vertexFiber π j)).card
      rotate_left
      · convert! H.edgesBetween_fibers π ne using 1
        congr! 5
      rw [show H = G.inducedOn U from rfl,G.edgesBetween_inducedOn_original,fiber,fiber]
      apply weightBetween_edges weights
      apply disjoint_left.mpr
      intro x hi hj
      rw [← fiber] at hi hj
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hi
      have hv : u ∈ vertexFiber π j := mem_originalVertices.mp hj
      exact ne ((mem_vertexFiber.mp hu).symm.trans (mem_vertexFiber.mp hv))

theorem colorable_blockTable {D : ℕ} (col : G.Colorable D) (B : Fin a → Finset (Fin n))
    (apart : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (tight : ∀ i, G.Tight D (B i)) :
    (BoundedOrder.color (blockTable μ B) D).isSome := by
  let U := univ.biUnion B
  obtain ⟨π,hπ⟩ := block_projection_of_disjoint B apart
  let H := G.inducedOn U
  have fits (i : Fin a) : H.Tight D (vertexFiber π i) := G.tight_inducedOn _ (hπ i ▸ tight i)
  apply (BoundedOrder.color_isSome_iff _ (H.contract π) (blockTable_of_fibers weights U π B hπ) D).mpr
  exact H.colorable_contract (G.colorable_inducedOn col U) π (fun i _ => fits i)

theorem blockTable_named {W F : Type*} [Fintype F] (R : Multigraph W F) (e : Fin a ≃ W)
    (B : Fin a → Finset (Fin n)) (apart : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (pairs : ∀ i j, i ≠ j → (G.edgesBetween (B i) (B j)).card = R.multiplicity (e i) (e j)) (D : ℕ) :
    (BoundedOrder.color (blockTable μ B) D).isSome ↔ R.Colorable D := by
  let H := R.reindex e.symm (Equiv.refl F)
  have read : ∀ q, blockTable μ B q = (H.bundle q).card := by
    intro q
    induction q using Sym2.inductionOn with
    | _ i j =>
      change (if i = j then 0 else weightBetween μ (B i) (B j)) = _
      rw [H.bundle_mk]
      change _ = H.multiplicity i j
      by_cases ne : i = j
      · simp [ne,Multigraph.multiplicity_self]
      · have val := R.reindex_multiplicity e.symm (Equiv.refl F) (e i) (e j)
        simp only [Equiv.symm_apply_apply] at val
        exact (ite_eq_right ne).trans ((weightBetween_edges weights (apart i j ne)).trans ((pairs i j ne).trans val.symm))
  exact (BoundedOrder.color_isSome_iff _ H read D).trans (R.reindex_colorable ..)

end Overfull.V69.Algorithm
