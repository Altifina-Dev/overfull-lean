import Overfull.BipartiteRequests
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin

/-! Splitting an integral regular directed multigraph into directed cycle
covers (v69, Lemma 5.3). Loops are allowed in the padded matrix. -/

namespace Overfull.V69.Palette.Circulation
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem supported_permutation (M : V → V → ℕ) {k : ℕ} (hk : 0 < k)
    (row : ∀ x, ∑ y, M x y = k) (col : ∀ y, ∑ x, M x y = k) :
    ∃ p : Equiv.Perm V, ∀ x, 0 < M x (p x) := by
  let N (x : V) := univ.filter (fun y => 0 < M x y)
  have hall (X : Finset V) : X.card ≤ (X.biUnion N).card := by
    let B := X.biUnion N
    have H (x : V) (hx : x ∈ X) : ∑ y ∈ B, M x y = k := by
      rw [←row x]
      apply sum_subset (subset_univ B)
      intro y _ h
      by_contra! p
      exact h (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero p⟩⟩)
    have estimate : X.card*k ≤ B.card*k := calc
      _ = ∑ x ∈ X, ∑ y ∈ B, M x y := by rw [sum_congr rfl H]; simp
      _ = ∑ y ∈ B, ∑ x ∈ X, M x y := sum_comm
      _ ≤ ∑ y ∈ B, ∑ x, M x y := sum_le_sum (fun y _ => sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
      _ = _ := by simp [col]
    exact Nat.le_of_mul_le_mul_right estimate hk
  obtain ⟨f,inj,yes⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩),
    fun x => (mem_filter.mp (yes x)).2⟩

/-- Natural matrix entries are arc multiplicities. Every arc multiplicity
is the exact number of occurrences in the resulting permutation matrices. -/
theorem cycle_covers (k : ℕ) (M : V → V → ℕ) (row : ∀ x, ∑ y, M x y = k)
    (col : ∀ y, ∑ x, M x y = k) :
    ∃ p : Fin k → Equiv.Perm V, ∀ x y, M x y = ∑ i, if p i x=y then 1 else 0 := by
  induction k generalizing M with
  | zero =>
    refine ⟨Fin.elim0,fun x y => ?_⟩
    have h := (sum_eq_zero_iff_of_nonneg (fun z _ => Nat.zero_le (M x z))).mp (row x) y (mem_univ _)
    simp [h]
  | succ k ih =>
    obtain ⟨p,hp⟩ := supported_permutation M (Nat.succ_pos k) row col
    let rem (x y : V) := M x y - (if p x=y then 1 else 0)
    have entry (x y : V) : rem x y + (if p x=y then 1 else 0) = M x y := by
      dsimp [rem]
      split_ifs with eq
      · subst y
        have := hp x
        omega
      · omega
    have one (y : V) : (∑ x, if p x=y then 1 else 0 : ℕ) = 1 := by
      simp only [←p.eq_symm_apply,sum_ite_eq',mem_univ,ite_true]
    have rows (x : V) : ∑ y, rem x y = k := by
      have h := row x
      simp_rw [←entry x] at h
      simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true] at h
      omega
    have cols (y : V) : ∑ x, rem x y = k := by
      have h := col y
      simp_rw [←entry _ y] at h
      rw [sum_add_distrib,one] at h
      omega
    obtain ⟨q,hq⟩ := ih rem rows cols
    refine ⟨Fin.cons p q,fun x y => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,←hq]
    rw [←entry x y,add_comm]

end Overfull.V69.Palette.Circulation
