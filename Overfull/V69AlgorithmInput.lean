import Overfull.V69AlgorithmOddCut

/-! A binary input length and the depth of the density binary search.
The table contains an ordered row for each named vertex. -/

namespace Overfull.V69.Algorithm

open Finset

variable {n : ℕ}

def inputLength (μ : Sym2 (Fin n) → ℕ) (r : ℕ) :=
  1+n+r.size+∑ u : Fin n, ∑ v : Fin n, (1+(μ s(u,v)).size)

theorem bits_add (a b : ℕ) : (a+b).size ≤ a.size+b.size := by
  rcases a with _|a
  · simp
  rcases b with _|b
  · simp
  rw [Nat.size_le,pow_add]
  have ltA := Nat.lt_size_self (a+1)
  have ltB := Nat.lt_size_self (b+1)
  have aa : 1 ≤ 2^(a+1).size := Nat.one_le_two_pow
  have bb : 1 ≤ 2^(b+1).size := Nat.one_le_two_pow
  nlinarith only [ltA,ltB,Nat.sub_add_cancel aa,Nat.sub_add_cancel bb,
    Nat.zero_le ((2^(a+1).size-1)*(2^(b+1).size-1))]

theorem bits_sum {α : Type*} (A : Finset α) (f : α → ℕ) :
    (∑ a ∈ A, f a).size ≤ ∑ a ∈ A, (f a).size := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A fresh ih =>
    rw [sum_insert fresh,sum_insert fresh]
    exact (bits_add ..).trans (Nat.add_le_add_left ih _)

theorem input_sizes (μ : Sym2 (Fin n) → ℕ) (r : ℕ) :
    0 < inputLength μ r ∧ n ≤ inputLength μ r ∧ (totalEdges μ).size ≤ inputLength μ r ∧
      (maximumDegree μ).size ≤ inputLength μ r := by
  let bits := ∑ u : Fin n,∑ v : Fin n, (1+(μ s(u,v)).size)
  have table : (weightBetween μ univ univ).size ≤ bits := by
    apply (bits_sum ..).trans
    apply sum_le_sum
    intro u _
    apply (bits_sum ..).trans
    exact sum_le_sum fun v _ => Nat.le_add_left _ _
  have total : (totalEdges μ).size ≤ bits := (Nat.size_le_size (Nat.div_le_self _ 2)).trans table
  have degree : maximumDegree μ ≤ weightBetween μ univ univ := by
    apply Finset.sup_le
    exact fun u hu => single_le_sum (f := rowWeight μ) (fun _ _ => Nat.zero_le _) hu
  change 0<1+n+r.size+bits ∧ n≤1+n+r.size+bits ∧ (totalEdges μ).size≤1+n+r.size+bits ∧
    (maximumDegree μ).size≤1+n+r.size+bits
  have deg := (Nat.size_le_size degree).trans table
  omega

/-- Instrument each visited bit position of the same descending-bit search. -/
def searchTrace (accept : ℕ → Bool) : ℕ → ℕ → ℕ × ℕ
  | 0, lo => (lo,0)
  | j+1, lo =>
    let next := lo+2^j
    let out := searchTrace accept j (if accept next then next else lo)
    (out.1,out.2+1)

theorem searchTrace_spec (accept : ℕ → Bool) (k lo : ℕ) :
    searchTrace accept k lo = (Cover.searchBits accept k lo,k) := by
  induction k generalizing lo with
  | zero => rfl
  | succ k ih => simp only [searchTrace,Cover.searchBits,ih]

theorem leastFeasible_search (μ : Sym2 (Fin n) → ℕ) (minimum : ℕ → Finset (Fin n)) (r : ℕ) :
    let m := totalEdges μ
    let out := searchTrace (fun j => decide (j≤m) && feasibleTest μ minimum (m-j)) m.size 0
    m-out.1 = leastFeasible μ minimum ∧ out.2 ≤ inputLength μ r := by
  intro m out
  exact ⟨by simp [out,leastFeasible,Cover.maximum,searchTrace_spec,m],
    by simpa [out,searchTrace_spec,m] using (input_sizes μ r).2.2.1⟩

end Overfull.V69.Algorithm
