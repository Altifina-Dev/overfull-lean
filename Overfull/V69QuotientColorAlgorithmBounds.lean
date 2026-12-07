import Overfull.V69QuotientColorStar
import Mathlib.Analysis.RCLike.Basic

/-! The numerical small-order and large-order branches of v69 Theorem 13.5. -/

namespace Overfull.V69.QuotientColor

open Finset Cover

/-- Uniform bound for the size of the enlarged cover for reciprocal parameter 1/k. -/
def coverBound (k h : ℕ) := h+2*k*h

/-- Above this multiple of the multiplicity all round and reserve estimates apply. -/
def cutoff (k h : ℕ) := 2*k*(k*coverBound k h+1)

theorem coverBound_mono {a h : ℕ} (k : ℕ) (ha : a ≤ h) :
    coverBound k a ≤ coverBound k h := Nat.add_le_add ha (Nat.mul_le_mul_left _ ha)

theorem cutoff_mono {a h : ℕ} (k : ℕ) (ha : a ≤ h) : cutoff k a ≤ cutoff k h :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (coverBound_mono k ha)) _)

theorem exists_parameter {c : ℝ} (hc : 0 < c) : ∃ k : ℕ, 0 < k ∧ 100 < (k : ℝ)*c := by
  obtain ⟨k,hk⟩ := exists_nat_gt (100/c)
  have h := (div_lt_iff₀ hc).mp hk
  refine ⟨k,?_,h⟩
  by_contra! h0
  norm_num [show k = 0 by omega] at h

theorem small_order {n k D r h : ℕ} (A : Finset (Fin n)) {c : ℝ} (hc : 0 < c)
    (hr : 0 < r) (ha : A.card ≤ h)
    (outer : ((Aᶜ.card : ℕ) : ℝ) ≤ (1-c)*D/r) (small : ¬cutoff k A.card*r ≤ D) :
    n ≤ h+cutoff k h := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have bound : (Aᶜ.card*r : ℕ) ≤ D := by
    have e := (le_div_iff₀ hr').mp outer
    have d : 0 ≤ (D : ℝ) := Nat.cast_nonneg _
    have w : (Aᶜ.card : ℝ)*r ≤ D := e.trans (by nlinarith [mul_nonneg hc.le d])
    exact_mod_cast w
  have lt : Aᶜ.card < cutoff k A.card := Nat.lt_of_mul_lt_mul_right (bound.trans_lt (by omega))
  have card : A.card + Aᶜ.card = n := by simp
  have mono := cutoff_mono k ha
  omega

variable {n : ℕ}

structure ExtensionBounds (μ : Pair n → ℕ) (D r k : ℕ) (S : Finset (Fin n)) : Prop where
  cap : ∀ a ∈ Sᶜ, ∀ b ∈ Sᶜ, μ s(a,b) ≤ r
  point : ∀ u ∈ Sᶜ, k*toSet μ u S ≤ D
  total : ∑ u ∈ Sᶜ, toSet μ u S ≤ S.card*D
  moves : k*((k*S.card)*r) ≤ D
  reserve : k*r+8*D ≤ k*(D-(Sᶜ.card+(k*S.card+1))*r)
  rounds : (Sᶜ.card+(k*S.card+1))*r ≤ D

theorem large_bounds (μ : Pair n → ℕ) (A : Finset (Fin n)) {k D r : ℕ} {c : ℝ}
    (hk : 0 < k) (hc : 100 < (k : ℝ)*c) (hr : 0 < r) (hD : 0 < D)
    (outer : ((Aᶜ.card : ℕ) : ℝ) ≤ (1-c)*D/r)
    (deg : ∀ u, toSet μ u univ ≤ D) (cap : ∀ a ∉ A, ∀ b ∉ A, μ s(a,b) ≤ r)
    (large : cutoff k A.card*r ≤ D) : ExtensionBounds μ D r k (enlarged μ D k A) := by
  let S := enlarged μ D k A
  let H := coverBound k A.card
  have sz : S.card ≤ H := enlarged_bound μ A hD deg
  have AS : A ⊆ S := subset_union_left
  have U : Sᶜ ⊆ Aᶜ := compl_subset_compl.mpr AS
  have cu := card_le_card U
  have Hk : H ≤ k*H := Nat.le_mul_of_pos_left H hk
  have grow : 2*k*A.card ≤ k*H+1 := by dsimp [H,coverBound] at Hk ⊢; omega
  have outerRoom : 2*k*((2*k*A.card)*r) ≤ D := by
    apply le_trans _ large
    change 2*k*((2*k*A.card)*r) ≤ (2*k*(k*H+1))*r
    rw [Nat.mul_assoc (2*k) (k*H+1)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ grow)
  have pads : k*((k*S.card+1)*r) ≤ D := by
    apply le_trans _ large
    change k*((k*S.card+1)*r) ≤ (2*k*(k*H+1))*r
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ sz) _))
  have kr : k*r ≤ D := by
    apply le_trans _ pads
    apply Nat.mul_le_mul_left
    exact Nat.le_mul_of_pos_left _ (by omega)
  have sparse : k*(Sᶜ.card*r)+100*D ≤ k*D := by
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have e := (le_div_iff₀ hr').mp outer
    have cU : (Sᶜ.card : ℝ) ≤ Aᶜ.card := by exact_mod_cast cu
    have w := (mul_le_mul_of_nonneg_right cU hr'.le).trans e
    have e' := mul_le_mul_of_nonneg_left w (Nat.cast_nonneg k)
    have h' := mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg D)
    have final : (k : ℝ)*(Sᶜ.card*r)+100*D ≤ k*D := by nlinarith only [e',h']
    exact_mod_cast final
  let s := Sᶜ.card+(k*S.card+1)
  have sum : k*(s*r) = k*(Sᶜ.card*r)+k*((k*S.card+1)*r) := by dsimp [s]; ring
  have all : k*(s*r)+k*r+8*D ≤ k*D := by omega
  have rounds : s*r ≤ D := Nat.le_of_mul_le_mul_left (by omega : k*(s*r) ≤ k*D) hk
  have reserve : k*r+8*D ≤ k*(D-s*r) := by rw [Nat.mul_sub]; omega
  refine ⟨fun a ha b hb => cap a (mem_compl.mp (U ha)) b (mem_compl.mp (U hb)),
    fun u hu => outside_load μ A hD deg cap outerRoom u (mem_compl.mp hu),
    crossing_le μ S Sᶜ deg,?_,reserve,rounds⟩
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))).trans pads

end Overfull.V69.QuotientColor
