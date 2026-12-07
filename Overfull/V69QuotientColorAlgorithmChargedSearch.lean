import Overfull.V69QuotientColorAlgorithmSearch

/-! Charges for the actual bounded-order and extraction searches in Theorem 13.5.
A bounded-witness scan is charged its full candidate list, including any suffix
skipped after the first rejection. -/

namespace Overfull.V69.QuotientColor.Work

open Finset Cover Extraction

def orderUnit (N : ℕ) :=
  1+(N*N+1)*2^(N*N)+(2^(N*N)+1)^(N*N+1)*2^(2^(N*N))

/-- Charge one for dispatch, a node per matching-pattern decision, and one slot per
carry/digit combination per bit (including an allowance for the initial carry table). -/
def orderCharge {n : ℕ} (μ : Pair n → ℕ) (D : ℕ) :=
  1+BoundedOrder.Backtrack.visits (BoundedOrder.valid μ) (BoundedOrder.livePairs μ) ∅ +
    (D.size+1)*((BinaryCarries.allCarries ((BoundedOrder.pairs n).length+1)
      (BoundedOrder.patterns μ).length).length*(BinaryCarries.allDigits (BoundedOrder.patterns μ).length).length)

theorem orderCharge_le {n N : ℕ} (μ : Pair n → ℕ) (D : ℕ) (small : n ≤ N) :
    orderCharge μ D ≤ (D.size+1)*orderUnit N := by
  let Q := (2^(N*N)+1)^(N*N+1)*2^(2^(N*N))
  have digit := bounded_order_tests μ 1 small
  norm_num [Nat.size] at digit
  have sq := Nat.mul_le_mul small small
  have live : (BoundedOrder.livePairs μ).length ≤ N*N := by
    unfold BoundedOrder.livePairs
    rw [List.length_reverse]
    exact (List.length_filter_le ..).trans ((List.dedup_sublist _).length_le.trans
      ((BoundedOrder.dimensions μ).1.le.trans sq))
  have states : (BoundedOrder.patterns μ).length ≤ 2^(N*N) :=
    (BoundedOrder.dimensions μ).2.trans (Nat.pow_le_pow_right (by decide) sq)
  have visited := (BoundedOrder.Backtrack.visit_bound (BoundedOrder.valid μ) (BoundedOrder.livePairs μ) ∅).2
  have nodes := visited.trans (Nat.mul_le_mul (Nat.succ_le_succ live) states)
  unfold orderCharge orderUnit
  rw [Nat.mul_add]
  exact Nat.add_le_add (by
    apply (Nat.add_le_add_left nodes 1).trans
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (Nat.mul_le_mul_left _ digit)

def scanCharge {n : ℕ} (μ : Pair n → ℕ) (D s : ℕ) :=
  ((shortLists n (3*s-1)).map (fun W => 1+orderCharge (restrictWeights μ W) D)).sum

def scanBound (n H dBits : ℕ) :=
  listBound n (3*H-1)*(1+(dBits+1)*orderUnit (3*H-1))

theorem scanCharge_le {n s H d b : ℕ} (μ : Pair n → ℕ) (small : s ≤ H) (size : d.size ≤ b) :
    scanCharge μ d s ≤ scanBound n H b := by
  let f (W : List (Fin n)) := 1+orderCharge (restrictWeights μ W) d
  let L := shortLists n (3*s-1)
  have each (x) (hx : x ∈ L.map f) : x ≤ 1+(b+1)*orderUnit (3*H-1) := by
    obtain ⟨W,mem,rfl⟩ := List.mem_map.mp hx
    apply Nat.add_le_add_left
    exact (orderCharge_le _ _ (witness_order small _ mem)).trans
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ size))
  have sz := (cover_witness_tests_le n s).trans (listBound_mono le_rfl (by omega : 3*s-1 ≤ 3*H-1))
  apply ((L.map f).sum_le_length_nsmul _ each).trans
  simpa [scanBound,L] using Nat.mul_le_mul_right
    (1+(b+1)*orderUnit (3*H-1)) sz

/-- Charge the probed integers, following the same chosen prefix as the binary search. -/
def bitsCharge (accept : ℕ → Bool) (charge : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, lo =>
    let mid := lo+2^j
    charge mid + bitsCharge accept charge j (if accept mid then mid else lo)

theorem bitsCharge_le (test : ℕ → Bool) (charge : ℕ → ℕ) (b : ℕ) (each : ∀ t, charge t ≤ b)
    (j lo : ℕ) : bitsCharge test charge j lo ≤ j*b := by
  induction j generalizing lo with
  | zero => simp [bitsCharge]
  | succ j ih =>
    rw [bitsCharge,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih _) (each _)

variable {n : ℕ}

/-- One probe, a degree-table scan, and the induced subproblems of the residual test.
The charge includes the full scan even when a capacity comparison ends the probe early. -/
def probeCharge (s : ℕ) (y : Option (Pair n) → ℕ) (M : Row n) (t : ℕ) :=
  let z := drop column y M t
  1+n*n+scanCharge (fun p => z (some p)) (z none) s

def extractionCharge (s : ℕ) (y : Option (Pair n) → ℕ) : List (Row n) → ℕ
  | [] => 0
  | M::tail =>
    let accept := mayTake column (residualTest n s) y M
    let t := maximum accept (y none)
    1+bitsCharge (fun j => decide (j ≤ y none) && accept j) (probeCharge s y M) (y none).size 0 +
      extractionCharge s (drop column y M t) tail

theorem extractionCharge_le (s H : ℕ) (small : s ≤ H) (y : Option (Pair n) → ℕ)
    (rows : List (Row n)) {b : ℕ} (size : (y none).size ≤ b) :
    extractionCharge s y rows ≤ rows.length * (1+b*(1+n*n+scanBound n H b)) := by
  induction rows generalizing y with
  | nil => simp [extractionCharge]
  | cons M tail ih =>
    let t := maximum (mayTake column (residualTest n s) y M) (y none)
    have rem (j) : ((drop column y M j) none).size ≤ b := (Nat.size_le_size (Nat.sub_le ..)).trans size
    have probes (j) : probeCharge s y M j ≤ 1+n*n+scanBound n H b :=
      Nat.add_le_add_left (scanCharge_le _ small (rem j)) _
    have bits := (bitsCharge_le (fun j => decide (j ≤ y none) && mayTake column (residualTest n s) y M j)
      _ _ probes (y none).size 0).trans (Nat.mul_le_mul_right _ size)
    rw [extractionCharge,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih _ (rem t)) (Nat.add_le_add_left bits _)

def coverCharge (μ : Pair n → ℕ) (D : ℕ) (S : Finset (Fin n)) :=
  let ν := starWeights μ S
  let rows := rowsFor ν S.card
  1+scanCharge ν D S.card +
    if (witness? ν D S.card).isSome then 0 else
      (candidateRows n S.card).length + extractionCharge S.card (data ν D) rows

def coverMajorant (n H b : ℕ) :=
  1+scanBound n H b + (listBound (n*n) H + listBound (n*n) H * (1+b*(1+n*n+scanBound n H b)))

theorem coverCharge_le (μ : Pair n → ℕ) (D : ℕ) (S : Finset (Fin n)) {H b : ℕ}
    (small : S.card ≤ H) (size : D.size ≤ b) : coverCharge μ D S ≤ coverMajorant n H b := by
  let ν := starWeights μ S
  have rows := (cover_row_candidates_le n S.card).trans (listBound_mono le_rfl small)
  have filtered : (rowsFor ν S.card).length ≤ listBound (n*n) H := (List.length_filter_le ..).trans rows
  unfold coverCharge coverMajorant
  apply Nat.add_le_add (Nat.add_le_add_left (scanCharge_le _ small size) 1)
  split
  · exact Nat.zero_le _
  · exact Nat.add_le_add rows ((extractionCharge_le S.card H small _ _ size).trans
      (Nat.mul_le_mul_right _ filtered))

end Overfull.V69.QuotientColor.Work
