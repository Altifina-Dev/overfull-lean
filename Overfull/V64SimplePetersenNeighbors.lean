import Overfull.V64OutsideAttachments
import Overfull.V64SharpBundleCover

/-! The three deleted bundles of the Petersen obstruction when the five
singleton vertices induce a simple graph, as used in Corollary 12.1(4). -/

namespace Overfull.V64.OutsideAttachments

open Finset PetersenWeights

def neighbor (z : PetersenVertex) (i : Fin 3) : PetersenVertex :=
  let p := ends (around z i)
  if p.1 = z then p.2 else p.1

theorem neighbor_injective : ∀ z, Function.Injective (neighbor z) := by decide
theorem neighbors_eq : ∀ z v, PetersenAdjacent z v ↔ ∃ i, v = neighbor z i := by decide
theorem neighbors_independent : ∀ z i j, ¬ PetersenAdjacent (neighbor z i) (neighbor z j) := by decide
theorem neighbor_ne : ∀ z i, neighbor z i ≠ z := by decide

private theorem slot_ends : ∀ z i, ends (around z i) = (z,neighbor z i) ∨
    ends (around z i) = (neighbor z i,z) := by decide
private theorem three : ∀ i j : Fin 3, j = i ∨ j = i+1 ∨ j = i+2 := by decide

theorem simple_neighbor_weights {S : Finset PetersenVertex} {z : PetersenVertex} {D : ℕ}
    (large : 6 < D) (five : S.card = 5) (outside : z ∉ S)
    {w : Slot → ℕ} {c : Row → ℕ} (total : D = 3+∑ j, c j)
    (values : ∀ p, w p = 1 + c (rows p).1 + c (rows p).2)
    (cap : ∀ p, inside S p → w p ≤ 1) :
    (∃ i, w (around z i) = 1) ∧ ∀ i, ¬ meets S (around z i) → w (around z i) = 1 := by
  obtain ⟨i,h⟩ := matching_cases S five (exists_unblocked_row (r := 1) (by decide)
    (by omega) total values cap) z outside
  let a := around z i
  let b := around z (i+1)
  let d := around z (i+2)
  have zero {j : Row} (hj : blocked S j) : c j = 0 := by
    have := blocked_coefficient values cap hj
    omega
  rcases h with ⟨ha,hb,h₁,h₂⟩ | ⟨ha,x,y,hp,hb,hd⟩
  · have one : w d = 1 := by rw [values,zero h₁,zero h₂]
    refine ⟨⟨i+2,one⟩,?_⟩
    intro j h
    rcases three i j with rfl | rfl | rfl
    · exact (h ha).elim
    · exact (h hb).elim
    · exact one
  · obtain ⟨p,hj,hk,hS⟩ := hp
    have zb : c (first b x) = 0 := zero ⟨p,hj,hS⟩
    have zd : c (first d y) = 0 := zero ⟨p,hk,hS⟩
    have split (p : Slot) (u : Bool) : w p = 1+c (first p u)+c (first p (!u)) := by
      cases u <;> simp [values,first,Nat.add_comm,Nat.add_left_comm]
    have b1 : w b = 1 := by rw [split b x,zb,zero hb]
    have d1 : w d = 1 := by rw [split d y,zd,zero hd]
    refine ⟨⟨i+1,b1⟩,?_⟩
    intro j h
    rcases three i j with rfl | rfl | rfl
    · exact (h ha).elim
    · exact b1
    · exact d1

theorem simple_deleted_bundles {E : Type*} [Fintype E] {R : Multigraph PetersenVertex E} {D : ℕ}
    (obs : PetersenObstruction R D) (large : 6 < D) {S : Finset PetersenVertex} {z : PetersenVertex}
    (five : S.card = 5) (away : z ∉ S) (cap : ∀ u ∈ S, ∀ v ∈ S, R.multiplicity u v ≤ 1) :
    (∃ i, R.multiplicity z (neighbor z i) = 1) ∧
    ∀ i, neighbor z i ∉ S → R.multiplicity z (neighbor z i) = 1 := by
  obtain ⟨c,total,weights⟩ := coefficients_of_nonfactorizable obs.2.2.1 obs.2.1 obs.1.2
    (fun h => obs.not_colorable ⟨h.choose,h.choose_spec.1⟩)
  let w (p : Slot) := R.multiplicity (ends p).1 (ends p).2
  obtain ⟨⟨i,hi⟩,outside⟩ := simple_neighbor_weights (w := w) large five away total weights
    (fun p h => cap _ h.1 _ h.2)
  have count (j : Fin 3) : w (around z j) = R.multiplicity z (neighbor z j) := by
    dsimp only [w]
    rcases slot_ends z j with h | h <;> rw [h]
    exact SharpExpansion.swap_multiplicity R _ _
  refine ⟨⟨i,(count i).symm.trans hi⟩,?_⟩
  intro j hj
  rw [← count j]
  apply outside j
  rcases slot_ends z j with h | h <;> simp [meets,h,away,hj]

end Overfull.V64.OutsideAttachments
