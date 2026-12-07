import Overfull.V69QuotientColorAlgorithmBounds
import Mathlib.Data.Nat.Choose.Bounds

/-! Bounds on bounded-order states, cover candidate lists and the runs returned by the
star coloring. The cover and small-order parameters depend only on the fixed constants. -/

namespace Overfull.V69.QuotientColor

open Finset Cover Extraction

def listBound (m b : ℕ) := (b+1)*(m+1)^b

theorem listBound_mono {m m' b b' : ℕ} (hm : m ≤ m') (hb : b ≤ b') :
    listBound m b ≤ listBound m' b' := by
  apply Nat.mul_le_mul (by omega)
  exact (Nat.pow_le_pow_left (by omega : m+1 ≤ m'+1) b).trans
    (Nat.pow_le_pow_right (by omega) hb)

private theorem choose_sum_le (m b : ℕ) :
    ((List.range (b+1)).map (fun j => m.choose j)).sum ≤ listBound m b := by
  let L := (List.range (b+1)).map (fun j => m.choose j)
  have each (x : ℕ) (hx : x ∈ L) : x ≤ (m+1)^b := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    apply (Nat.choose_le_pow m j).trans
    exact (Nat.pow_le_pow_left (Nat.le_succ m) j).trans
      (Nat.pow_le_pow_right (by omega) (by have := List.mem_range.mp hj; omega))
  simpa [L,listBound] using L.sum_le_length_nsmul _ each

theorem cover_row_candidates_le (n s : ℕ) : (candidateRows n s).length ≤ listBound (n*n) s := by
  rw [candidateRows_size]
  apply (choose_sum_le _ _).trans (listBound_mono _ le_rfl)
  have h := (List.dedup_sublist (BoundedOrder.pairs n)).length_le
  simpa [(BoundedOrder.dimensions (fun _ : Pair n => 0)).1] using h

theorem cover_witness_tests_le (n s : ℕ) : (shortLists n (3*s-1)).length ≤ listBound n (3*s-1) := by
  rw [number_of_tests]
  exact choose_sum_le ..

private theorem extract_length {n : ℕ} (s : ℕ) (y : Option (Pair n) → ℕ) (rows : List (Row n)) :
    (extract column none (residualTest n s) y rows).length = rows.length := by
  induction rows generalizing y with
  | nil => rfl
  | cons m rest ih => simp [extract,ih]

theorem star_length {n D : ℕ} (μ : Pair n → ℕ) (S : Finset (Fin n)) {L : List (Row n × ℕ)}
    (found : starColor μ S D = some L) : L.length ≤ listBound (n*n) S.card := by
  unfold starColor coverColor at found
  cases h : witness? (starWeights μ S) D S.card with
  | some _ => simp [h] at found
  | none =>
    simp [h] at found
    subst L
    apply (List.length_filter_le ..).trans
    rw [extract_length]
    exact (List.length_filter_le ..).trans (cover_row_candidates_le ..)

theorem bounded_order_length {n D N : ℕ} (μ : Pair n → ℕ) {L : List (Row n × ℕ)}
    (found : BoundedOrder.color μ D = some L) (small : n ≤ N) : L.length ≤ 2^(N*N) := by
  obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp found
  simp only [List.length_map,List.length_finRange]
  exact (BoundedOrder.dimensions μ).2.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul small small))

/-- The state/digit test bound of the finite-order solver, uniformly for all orders at most N. -/
theorem bounded_order_tests {n N : ℕ} (μ : Pair n → ℕ) (D : ℕ) (small : n ≤ N) :
    D.size * ((BinaryCarries.allCarries ((BoundedOrder.pairs n).length+1)
      (BoundedOrder.patterns μ).length).length * (BinaryCarries.allDigits (BoundedOrder.patterns μ).length).length) ≤
    D.size * ((2^(N*N)+1)^(N*N+1)*2^(2^(N*N))) := by
  apply (BoundedOrder.candidate_tests_bound μ D).trans
  have sq := Nat.mul_le_mul small small
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) sq
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul
  · exact (Nat.pow_le_pow_left (Nat.succ_le_succ p) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ sq))
  · exact Nat.pow_le_pow_right (by decide) p

end Overfull.V69.QuotientColor
