import Overfull.V64GeneralClassCompression
import Overfull.V64ApplicationsCritical
import Overfull.V64SharpEraseTight
import Overfull.V64SheetDegrees
import Overfull.V64CoreBounds

/-! The order-nine theorem implies that every feasible graph on nine
vertices with fewer than 4Δ copies is Δ-colorable. -/

namespace Overfull.V69.Sharp

open Finset Overfull.V64 Overfull.V64.Multigraph
open scoped Classical

private theorem same_card {V W E F : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    (G : Multigraph V E) (H : Multigraph W F) (e : V ≃ W)
    (pairs : ∀ u v, G.multiplicity u v = H.multiplicity (e u) (e v)) :
    Fintype.card E = Fintype.card F := by
  have degrees (v : V) : G.degree v = H.degree (e v) := by
    simp only [← WeightedPartition.sum_multiplicity,pairs,e.sum_comp]
  have sum := e.sum_comp H.degree
  rw [← funext degrees,G.sum_degree,H.sum_degree] at sum
  omega

theorem nine_colorable (nine : PlantholtTipnisNine) {V E : Type} [Fintype V] [Fintype E]
    (G : Multigraph V E) {D : ℕ} (size : Fintype.card V = 9)
    (feasible : G.Feasible D) (few : Fintype.card E < 4*D) : G.Colorable D := by
  classical
  let _ : DecidableEq PetersenVertex := fun _ _ => Classical.propDecidable _
  by_contra bad
  obtain ⟨b,R,z,e,obs,pairs⟩ := nine D V E G size feasible bad
  let U := (univ : Finset PetersenVertex).erase z
  let eraseEquiv : {v : PetersenVertex // v ≠ z} ≃ U :=
    { toFun := fun v => ⟨v.val,mem_erase.mpr ⟨v.property,mem_univ _⟩⟩
      invFun := fun v => ⟨v.val,(mem_erase.mp v.property).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have card := same_card G (R.inducedOn U) (e.trans eraseEquiv) (by
    intro u v
    rw [R.multiplicity_inducedOn]
    exact pairs u v)
  have even : Even R.order := ⟨5,by change Fintype.card PetersenVertex = 5+5; decide⟩
  have tight := (R.tight_erase_of_even_regular z obs.2.1 even).2
  have nine' : U.card = 9 := by simp [U,show Fintype.card PetersenVertex = 10 by decide]
  change 2*(R.inducedEdges U).card = D*(U.card-1) at tight
  rw [nine'] at tight
  rw [Fintype.card_coe] at card
  omega

theorem feasible_keep {V E : Type} [Fintype E] (G : Multigraph V E) {D : ℕ}
    (feasible : G.Feasible D) (F : Finset E) : (G.onEdges F).Feasible D := by
  constructor
  · intro v
    rw [G.degree_onEdges]
    exact (card_le_card (fun e he => G.mem_incidentEdges.mpr (mem_filter.mp he).2)).trans (feasible.1 v)
  · intro X odd
    rw [G.inducedEdgeCount_onEdges]
    exact (Nat.mul_le_mul_left 2 (card_le_card inter_subset_right)).trans (feasible.2 X odd)

end Overfull.V69.Sharp
