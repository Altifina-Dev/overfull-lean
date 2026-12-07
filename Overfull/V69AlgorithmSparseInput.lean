import Overfull.V69AlgorithmInput

/-! An explicit sparse binary encoding for the procedures of Section 13.
Unlisted pairs have multiplicity zero. A query scans at most one copy of
the input list, and the dense-table length used in the other complexity
bounds is polynomial in this sparse encoding length. -/

namespace Overfull.V69.Algorithm

open Finset

variable {n : ℕ}

abbrev SparseInput (n : ℕ) := List (Sym2 (Fin n) × ℕ)

def readPair (L : SparseInput n) (p : Sym2 (Fin n)) : ℕ :=
  match L with
  | [] => 0
  | (q,w)::tail => if p=q then w else readPair tail p

def readTrace (L : SparseInput n) (p : Sym2 (Fin n)) : ℕ × ℕ :=
  match L with
  | [] => (0,0)
  | (q,w)::tail =>
    if p=q then (w,1) else
      let z := readTrace tail p
      (z.1,z.2+1)

theorem readTrace_spec (L : SparseInput n) (p : Sym2 (Fin n)) :
    (readTrace L p).1 = readPair L p ∧ (readTrace L p).2 ≤ L.length := by
  induction L with
  | nil => simp [readTrace,readPair]
  | cons entry t ih =>
    obtain ⟨q,w⟩ := entry
    by_cases h : p=q <;> simp [readTrace,readPair,h,ih.1,ih.2]

def entryBits (e : Sym2 (Fin n) × ℕ) : ℕ := 1+2*n.size+e.2.size

def sparseLength (L : SparseInput n) (r : ℕ) := 1+n+r.size+(L.map entryBits).sum

theorem readPair_size (L : SparseInput n) (p : Sym2 (Fin n)) :
    (readPair L p).size ≤ (L.map entryBits).sum := by
  induction L with
  | nil => simp [readPair]
  | cons entry t ih =>
    obtain ⟨q,w⟩ := entry
    by_cases h : p=q <;> simp [readPair,h,entryBits] at ih ⊢ <;> omega

theorem readTrace_input (L : SparseInput n) (p : Sym2 (Fin n)) (r : ℕ) :
    (readTrace L p).2 ≤ sparseLength L r := by
  apply (readTrace_spec L p).2.trans
  have len : L.length ≤ (L.map entryBits).sum := by
    induction L with
    | nil => simp
    | cons h t ih => simp [entryBits] at ih ⊢; omega
  unfold sparseLength
  omega

theorem dense_of_sparse (L : SparseInput n) (r : ℕ) :
    inputLength (readPair L) r ≤ 2*(sparseLength L r+1)^3 := by
  let S := sparseLength L r
  have sn : n ≤ S := by dsimp [S,sparseLength]; omega
  have base : 1+n+r.size ≤ S := Nat.le_add_right ..
  have one (p) : 1+(readPair L p).size ≤ S+1 := by
    apply Nat.add_le_add (a := 1) (b := 1) le_rfl _ |>.trans_eq (Nat.add_comm ..)
    exact (readPair_size L p).trans (Nat.le_add_left ..)
  have matrix : (∑ u : Fin n, ∑ v : Fin n, (1+(readPair L s(u,v)).size)) ≤ n*(n*(S+1)) := calc
    _ ≤ ∑ _u : Fin n, ∑ _v : Fin n, (S+1) := sum_le_sum fun u _ => sum_le_sum fun v _ => one s(u,v)
    _ = _ := by simp
  change 1+n+r.size+_ ≤ 2*(S+1)^3
  calc
    _ ≤ S+n*(n*(S+1)) := Nat.add_le_add base matrix
    _ ≤ S+(S+1)*((S+1)*(S+1)) := by gcongr <;> omega
    _ ≤ _ := by nlinarith only [Nat.zero_le S,Nat.zero_le (S^2),Nat.zero_le (S^3)]

/-- Transfer a dense-table resource bound to an ordinary list of
nonzero binary pair weights. The resulting exponent is still absolute. -/
theorem sparse_power_bound (L : SparseInput n) (r coefficient exponent work : ℕ)
    (h : work ≤ coefficient*(inputLength (readPair L) r)^exponent) :
    work ≤ (coefficient*2^exponent)*(sparseLength L r+1)^(3*exponent) := by
  apply h.trans
  calc
    _ ≤ coefficient*(2*(sparseLength L r+1)^3)^exponent :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (dense_of_sparse L r) _)
    _ = _ := by rw [mul_pow,←pow_mul,Nat.mul_assoc]

end Overfull.V69.Algorithm
