import Overfull.V64BoundaryAlternative

/-! Scale and block-size estimates for the prescribed-family proof. -/

namespace Overfull.V64

open Finset
open scoped Classical

theorem general_class_scale {c : ℝ} (cp : 0 < c) (L : ℕ) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ {n d r : ℕ} (hr : 0 < r), n₀ ≤ n →
      (r:ℝ)*n ≤ (5-c)*d →
      L*r ≤ d ∧ L ≤ evenOrder d r hr ∧ 25*(r:ℝ) < c^2*d ∧ n ≤ 5*(evenOrder d r hr-1) := by
  obtain ⟨a,ha⟩ := exists_nat_gt (25/c^2)
  let m := max (L+1) a
  refine ⟨5*m,by have := le_max_left (L+1) a; dsimp [m]; omega,?_⟩
  intro n d r hr big dense
  have rn : r*n ≤ 5*d := by
    have read : (r:ℝ)*n ≤ 5*d := by nlinarith only [dense,mul_nonneg cp.le (Nat.cast_nonneg d)]
    exact_mod_cast read
  have msize : m*r ≤ d := by
    have fit := (Nat.mul_le_mul_left r big).trans rn
    apply Nat.le_of_mul_le_mul_left (c := 5) _ (by decide)
    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using fit
  have Lm : L ≤ m := (Nat.le_succ L).trans (le_max_left _ _)
  have Lsize := (Nat.mul_le_mul_right r Lm).trans msize
  have capacity := evenOrder_capacity d hr
  have qsize : L ≤ evenOrder d r hr := by
    have size : L*r ≤ (evenOrder d r hr-1)*r := by simpa [Nat.mul_comm] using Lsize.trans capacity
    have := Nat.le_of_mul_le_mul_right size hr
    omega
  have pos : 0 < c^2 := sq_pos_of_pos cp
  have step : 25 < (a:ℝ)*c^2 := (div_lt_iff₀ pos).mp ha
  have mReal : (a:ℝ)*r ≤ d := by exact_mod_cast (Nat.mul_le_mul_right r (le_max_right (L+1) a)).trans msize
  have strict := mul_lt_mul_of_pos_right step (show (0:ℝ) < r by exact_mod_cast hr)
  have upper := mul_le_mul_of_nonneg_left mReal pos.le
  have order : n ≤ 5*(evenOrder d r hr-1) := by
    apply Nat.le_of_mul_le_mul_left (c := r) _ hr
    calc r*n ≤ 5*d := rn
         _ ≤ 5*(r*(evenOrder d r hr-1)) := Nat.mul_le_mul_left 5 capacity
         _ = _ := Nat.mul_left_comm ..
  exact ⟨Lsize,qsize,by nlinarith only [strict,upper],order⟩

theorem general_block_upper {V E : Type*} [Fintype V] [Fintype E] {G : Multigraph V E}
    {d r : ℕ} (hr : 0 < r) (cap : G.MultiplicityLE r) {X : Fin 4 → Finset V}
    (family : G.TightFamily d X) (order : Fintype.card V ≤ 5*(evenOrder d r hr-1)) :
    ∀ i, (X i).card ≤ 4*evenOrder d r hr-1 := by
  classical
  intro i
  have fit : ∑ j, (X j).card ≤ Fintype.card V := by
    rw [← card_biUnion (s := univ) (t := X) (fun i _ j _ ne => family.2 i j ne)]
    exact card_le_univ _
  have low := Multigraph.size_of_tight_family hr cap family
  have rest := card_nsmul_le_sum (univ.erase i) (fun j => (X j).card) (evenOrder d r hr-1) (fun j _ => low j)
  have three : (univ.erase i).card = 3 := by rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  rw [three,smul_eq_mul] at rest
  have split := add_sum_erase univ (fun j => (X j).card) (mem_univ i)
  omega

end Overfull.V64
