import Overfull.V64ReplacementShores

/-! Record the disjoint tight blocks during successive vertex replacements. -/

namespace Overfull.V64.SharpExpansion

open Finset Multigraph
open scoped Classical

variable {V E W F : Type*} [Fintype E] [Fintype F] [Fintype W]

def HasBlocks (R : Multigraph V E) (mark : Fin 3 → V) (pending : Finset V) (b m d : ℕ) : Prop :=
  ∃ X : Fin b → Finset V,
    (∀ i, (X i).card = m ∧ R.Tight d (X i) ∧ Disjoint (X i) pending ∧ ∀ j, mark j ∉ X i) ∧
    ∀ i j, i ≠ j → Disjoint (X i) (X j)

theorem hasBlocks_zero (R : Multigraph V E) (p : Fin 3 → V) (pending : Finset V) (m d : ℕ) :
    HasBlocks R p pending 0 m d :=
  ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩

theorem hasBlocks_replace (R : Multigraph V E) (L : Multigraph W F) (z : W) {v : V}
    (pairing : R.incidentEdges v ≃ L.incidentEdges z) {p : Fin 3 → V} {pending : Finset V}
    (atV : v ∈ pending) (live : ∀ j, p j ≠ v) {b m d : ℕ} (size : L.order-1 = m)
    (reg : L.Regular d) (even : Even L.order) (old : HasBlocks R p pending b m d) :
    HasBlocks (R.replaceVertex L v z pairing) (fun j => Sum.inl ⟨p j,live j⟩)
      (replacementLiftsSet v z (pending.erase v)) (b+1) m d := by
  classical
  obtain ⟨X,data,pairs⟩ := old
  let new := replacementBlock v z
  let lift (i : Fin b) := replacementLiftsSet v z (X i)
  let A : Fin (b+1) → Finset (ReplacementVertex v z) := Fin.cases new lift
  have away (i : Fin b) : v ∉ X i := fun h => disjoint_left.mp (data i).2.2.1 h atV
  refine ⟨A, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨(card_replacementBlock v z).trans size, tight_replacementBlock v z R L pairing reg even,
        (disjoint_lift_block v z _).symm, fun j => inl_notMem_replacementBlock v z _⟩
    · refine ⟨(card_replacementLiftsSet v z (X j) (away j)).trans (data j).1,
        tight_replacementLiftsSet v z R L pairing (away j) (data j).2.1,
        disjoint_replacementLiftsSet v z ((data j).2.2.1.mono_right (erase_subset _ _)), ?_⟩
      intro k h
      exact (data j).2.2.2 k ((inl_mem_replacementLiftsSet ..).mp h)
  · intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · intro j
      refine Fin.cases (fun h => (h rfl).elim) (fun c _ => (disjoint_lift_block v z (X c)).symm) j
    · intro j
      refine Fin.cases (fun _ => disjoint_lift_block v z (X a)) (fun c ne => ?_) j
      exact disjoint_replacementLiftsSet v z (pairs a c (fun eq => ne (congrArg Fin.succ eq)))

end Overfull.V64.SharpExpansion
