import Mathlib.Data.Nat.Size
import Overfull.V69BinaryCarries

/-! Binary search for the largest feasible repetition count in Lemma 13.4.
Each recursion level performs one feasibility test. -/

namespace Overfull.V69.Cover

def searchBits (accept : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | k+1, lo =>
      let mid := lo + 2^k
      searchBits accept k (if accept mid then mid else lo)

private theorem searchBits_spec (p : ℕ → Bool) (mono : ∀ i j, i ≤ j → p j → p i)
    (k lo : ℕ) (ok : p lo) : p (searchBits p k lo) ∧
      ∀ j, lo ≤ j → j < lo+2^k → p j → j ≤ searchBits p k lo := by
  induction k generalizing lo with
  | zero =>
    exact ⟨ok,fun _ _ lt _ => by simp only [pow_zero] at lt; exact Nat.le_of_lt_succ lt⟩
  | succ k ih =>
    let mid := lo+2^k
    by_cases hm : p mid
    · have h := ih mid hm
      simp only [searchBits,show p (lo+2^k) = true from hm,ite_true]
      refine ⟨h.1,fun j _ bound good => ?_⟩
      have low := h.2 mid le_rfl (by dsimp [mid]; have := Nat.two_pow_pos k; omega) hm
      by_cases above : mid ≤ j
      · apply h.2 j above _ good
        dsimp [mid]
        rw [pow_succ] at bound
        omega
      · exact (le_of_not_ge above).trans low
    · have h := ih lo ok
      simp only [searchBits]
      rw [ite_eq_right (show ¬p (lo+2^k) = true from hm)]
      refine ⟨h.1,fun j hj _ good => h.2 j hj ?_ good⟩
      exact lt_of_not_ge (fun high => hm (mono mid j high good))

def maximum (accept : ℕ → Bool) (limit : ℕ) :=
  searchBits (fun t => decide (t ≤ limit) && accept t) limit.size 0

theorem maximum_spec (p : ℕ → Bool) (limit : ℕ) (zero : p 0)
    (mono : ∀ i j, i ≤ j → j ≤ limit → p j → p i) :
    maximum p limit ≤ limit ∧ p (maximum p limit) ∧
      ∀ j, j ≤ limit → p j → j ≤ maximum p limit := by
  let test (t : ℕ) := decide (t ≤ limit) && p t
  have good (t) : test t = true ↔ t ≤ limit ∧ p t := by simp [test]
  have lower (i j : ℕ) (ij : i ≤ j) (ok : test j) : test i :=
    (good i).mpr ⟨ij.trans ((good j).mp ok).1,mono i j ij ((good j).mp ok).1 ((good j).mp ok).2⟩
  have h := searchBits_spec test lower limit.size 0 ((good 0).mpr ⟨Nat.zero_le _,zero⟩)
  obtain ⟨within,fits⟩ := (good _).mp h.1
  refine ⟨within,fits,fun j hj hit => h.2 j (Nat.zero_le _) ?_ ((good j).mpr ⟨hj,hit⟩)⟩
  simpa using hj.trans_lt (Nat.lt_size_self limit)

end Overfull.V69.Cover
