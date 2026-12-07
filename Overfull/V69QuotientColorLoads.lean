import Overfull.V69QuotientColorPlacement
import Mathlib.Algebra.Group.Fin.Basic

/-! Round j consists of the off-diagonal position pairs with sum j modulo
s. Each round is a matching, for any parity of s. The load includes the
diagonal contribution as a convenient harmless upper bound. -/

namespace Overfull.V69.QuotientColor

open Finset
variable {U : Type*} [Fintype U] [LinearOrder U] {s : ℕ} [NeZero s]

def load (C : U → Fin s → ℕ) (pos : U → Fin s) (i : Fin s) : ℕ :=
  ∑ u, C u (i+pos u)

def badPositions (C : U → Fin s → ℕ) (pos : U → Fin s) (D k : ℕ) :=
  univ.filter (fun i => D < k*load C pos i)

omit [LinearOrder U] in
theorem load_total (C : U → Fin s → ℕ) (pos : U → Fin s) :
    (∑ i, load C pos i) = ∑ u, ∑ j, C u j := by
  unfold load
  rw [sum_comm]
  exact sum_congr rfl fun u _ => Equiv.sum_comp (Equiv.addRight (pos u)) (C u)

omit [LinearOrder U] in
theorem bad_bound (C : U → Fin s → ℕ) (pos : U → Fin s) {D k a : ℕ} (pD : 0 < D)
    (budget : ∑ u, ∑ j, C u j ≤ a*D) : (badPositions C pos D k).card ≤ k*a := by
  let B := badPositions C pos D k
  have count : B.card*D ≤ k*(a*D) := calc
    _ = ∑ _i ∈ B, D := by simp
    _ ≤ ∑ i ∈ B, k*load C pos i := sum_le_sum fun _ hi => (mem_filter.mp hi).2.le
    _ = k*∑ i ∈ B, load C pos i := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ ((sum_le_sum_of_subset_of_nonneg (subset_univ B) (by simp)).trans
      ((load_total C pos).le.trans budget))
  exact Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_assoc] using count) pD

theorem improved_load (C : U → Fin s → ℕ) (pos : U → Fin s) (inj : Function.Injective pos)
    {r k D a : ℕ} (pD : 0 < D) (budget : ∑ u, ∑ j, C u j ≤ a*D) (localCap : ∀ u j, C u j ≤ r)
    (space : Fintype.card U+k*a ≤ s) (room : k*((k*a)*r) ≤ D) :
    let p' := relocate pos (badPositions C pos D k)
    ∀ u, k*load C p' (p' u) ≤ 2*D := by
  let B := badPositions C pos D k
  let M := toMove pos B
  let q := relocate pos B
  have small := bad_bound (k := k) C pos pD budget
  have fit := move_fits pos inj B (by dsimp [B]; omega)
  have size : M.card ≤ k*a := calc
    _ = (M.image pos).card := (card_image_of_injective _ inj).symm
    _ ≤ B.card := card_le_card fun _ h => by
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hu).2
    _ ≤ _ := small
  change ∀ u, k*load C q (q u) ≤ 2*D
  intro u
  have orig : k*load C pos (q u) ≤ D := by
    by_contra! h
    exact relocate_good pos B fit u (mem_filter.mpr ⟨mem_univ _,h⟩)
  have each (v : U) : C v (q u+q v) ≤ C v (q u+pos v)+(if v ∈ M then r else 0) := by
    by_cases hm : v ∈ M
    · simpa only [ite_eq_left hm] using (localCap v (q u+q v)).trans (Nat.le_add_left r _)
    · rw [show q v = pos v from relocate_stays pos B v hm,ite_eq_right hm,Nat.add_zero]
  have delta : load C q (q u) ≤ load C pos (q u)+M.card*r := by
    simpa [load,sum_add_distrib] using sum_le_sum (s := univ) (fun v _ => each v)
  have out := Nat.mul_le_mul_left k delta
  rw [Nat.mul_add] at out
  have room' := (Nat.mul_le_mul_left k (Nat.mul_le_mul_right r size)).trans room
  change k*load C q (q u) ≤ 2*D
  omega

end Overfull.V69.QuotientColor
