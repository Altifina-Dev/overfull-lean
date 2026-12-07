import Overfull.V64CriticalDoubledGraph
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The internal deficiency bound rules out the low-degree witness to a
failed perfect matching on the graph with a doubled vertex. All numerical
comparisons use the integer parameters d and r. -/

namespace Overfull.V64.CriticalMatching

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {H : SimpleGraph V}

theorem perfect_doubled (N : Pairing H) {y : V} (fixed : N.mate y = y)
    (degree : ∀ v, 2 ≤ H.degree v) {h r d : ℕ} (size : Fintype.card V+1 = 2*h)
    (large : 6*r < d) (room : (h+2)*r ≤ d)
    (budget : ∑ v, (d - r*H.degree v) ≤ d) :
    ∃ M : Pairing (doubled N y), M.missed = ∅ := by
  let J := doubled N y
  by_contra bad
  have doubledSize : Fintype.card (Option V) = 2*h := by simpa using size
  obtain ⟨k,kh,count⟩ := small_degrees_of_no_pairing (J := J) h doubledSize bad
  let A := univ.filter (fun v => J.degree v ≤ k)
  let B := A.image (base y)
  have sizeA : k+1 ≤ A.card := count
  have low (v : V) (hv : v ∈ B) : H.degree v ≤ k+1 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact (degree_base_le N y x).trans (Nat.add_le_add_right ((mem_filter.mp hx).2) 1)
  have sum : B.card*(d - r*(k+1)) ≤ d := by
    calc B.card*(d-r*(k+1)) = ∑ _v ∈ B, (d-r*(k+1)) := by simp
         _ ≤ ∑ v ∈ B, (d-r*H.degree v) := sum_le_sum (fun v hv =>
           Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (low v hv)) _)
         _ ≤ ∑ v, (d-r*H.degree v) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
         _ ≤ d := budget
  have bound : k ≤ B.card := by
    have cap : A.card ≤ B.card + 1 := base_image_card y A
    omega
  by_cases ksmall : k < 2
  · have absent : none ∉ A := by
      intro hit
      have lo : J.degree none ≤ k := (mem_filter.mp hit).2
      have bottom := degree_base_copy N fixed none rfl
      have := degree y
      change H.degree y ≤ J.degree none at bottom
      omega
    have cardB : B.card = A.card := base_image_card_of_no_copy y A absent
    have pos : 0 < k := by
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
      have deg := degree (base y a)
      have upper := low _ (mem_image_of_mem (base y) ha)
      omega
    have k1 : k = 1 := by omega
    have two := Nat.mul_le_mul_right (d-r*(k+1)) (show 2 ≤ B.card by omega)
    rw [k1] at two sum
    omega
  · have enough : r*(k+3) ≤ d := (Nat.mul_le_mul_left r (by omega : k+3 ≤ h+2)).trans
      ((Nat.mul_comm r (h+2)).le.trans room)
    have easy : r*(k+1) ≤ d := (Nat.mul_le_mul_left r (by omega : k+1 ≤ k+3)).trans enough
    have bound' := (Nat.mul_le_mul_right (d-r*(k+1)) bound).trans sum
    have shrink := Nat.sub_add_cancel enough
    have expand := Nat.sub_add_cancel easy
    have k2 := Nat.sub_add_cancel (by omega : 2 ≤ k)
    nlinarith only [Nat.zero_le ((k-2)*(d-r*(k+3))),shrink,expand,k2,large,bound',
      congrArg (fun t : ℕ => t*(d-r*(k+3))) k2,
      congrArg (fun t : ℕ => k*t) shrink,congrArg (fun t : ℕ => k*t) expand]

end Overfull.V64.CriticalMatching
