import Overfull.V69QuotientColorPalette
import Overfull.V69QuotientColorStar
import Overfull.V69QuotientColorLoads

/-! Sums of forbidden colors in disjoint rounds, measured using binary
run lengths. -/

namespace Overfull.V69.QuotientColor

open Finset Intervals Cover Extraction

theorem range_chunks (f : ℕ → ℕ) (r s : ℕ) :
    (∑ j ∈ range s, ∑ i ∈ Ico (j*r) (j*r+r), f i) = ∑ i ∈ range (s*r), f i := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ,ih,sum_range_add_sum_Ico _ (by omega),Nat.succ_mul]

variable {n : ℕ} (L : Runs (Row n))

theorem model_width {μ : Pair n → ℕ} {D : ℕ} (ok : Model column matching (data μ D) (counts L)) :
    width L = D := by simpa [incidence,none_column,mass_one,data] using ok.1 none

theorem model_copies {μ : Pair n → ℕ} {D : ℕ} (ok : Model column matching (data μ D) (counts L)) (p) :
    copies p L = μ p := by simpa [copies,incidence,some_column,data] using ok.1 (some p)

theorem mass_as_sum (f : Row n → ℕ) :
    mass f L = ∑ i ∈ range (width L), f (atColor L i) := by
  have H := window_sum L f (lo := 0) (len := width L) (by omega)
  rw [windowMass_spec] at H
  rw [mass_spec]
  rw [List.drop_zero,←length_expand L,List.take_length] at H
  simpa using H

def roundLoads (r s : ℕ) (u : Fin n) (j : Fin s) : ℕ := windowLoad u (j.val*r) r L

theorem round_le {r s : ℕ} (fits : s*r ≤ width L) (u : Fin n) (j : Fin s) :
    roundLoads L r s u j ≤ r := by
  have hj : j.val*r+r ≤ width L := (Nat.succ_mul j.val r ▸ Nat.mul_le_mul_right r j.isLt).trans fits
  change windowMass _ _ _ _ ≤ r
  rw [window_sum L _ hj]
  calc
    _ ≤ ∑ _i ∈ Ico (j.val*r) (j.val*r+r), 1 := sum_le_sum (fun _ _ => by split <;> omega)
    _ = _ := by simp

theorem rounds_le_total {r s : ℕ} (fits : s*r ≤ width L) (u : Fin n) :
    (∑ j, roundLoads L r s u j) ≤ mass (fun M => if touches u M then 1 else 0) L := by
  let f (i : ℕ) := if touches u (atColor L i) then 1 else 0
  have each (j : Fin s) : roundLoads L r s u j = ∑ i ∈ Ico (j.val*r) (j.val*r+r), f i := by
    exact window_sum L _ ((Nat.succ_mul j.val r ▸ Nat.mul_le_mul_right r j.isLt).trans fits)
  rw [sum_congr rfl (fun j _ => each j),Fin.sum_univ_eq_sum_range
      (fun j => ∑ i ∈ Ico (j*r) (j*r+r), f i),range_chunks,mass_as_sum]
  exact sum_le_sum_of_subset_of_nonneg (range_mono fits) (by simp)

end Overfull.V69.QuotientColor
