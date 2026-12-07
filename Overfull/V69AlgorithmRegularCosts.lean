import Overfull.V69RegularAlgorithm

/-! Charges for the regular five-set search, including every prefix of a
Petersen labeling, the support checks, and the five-cycle checks. -/

namespace Overfull.V69.Algorithm

open Finset Overfull.V64

variable {n : ℕ}

private theorem cells_card (X : RegularAlgorithm.Five n) (five : (RegularAlgorithm.outside X).card=5) :
    (RegularAlgorithm.cells X).card ≤ 10 := by
  apply (card_union_le ..).trans
  have a := (card_image_le (s := (univ : Finset (Fin 5))) (f := X))
  have b := (card_image_le (s := RegularAlgorithm.outside X) (f := ({·} : Fin n → Finset (Fin n))))
  simp only [card_univ,Fintype.card_fin] at a
  omega

private theorem partial_card (μ : Sym2 (Fin n) → ℕ) {pool : Finset (Finset (Fin n))} (ten : pool.card ≤ 10)
    (ws : List PetersenVertex) : (RegularAlgorithm.partialNames μ pool ws).card ≤ 10^ws.length := by
  induction ws with
  | nil => simp [RegularAlgorithm.partialNames]
  | cons a t ih =>
    rw [RegularAlgorithm.partialNames,List.length_cons,pow_succ]
    apply card_biUnion_le.trans
    calc _ ≤ ∑ _C ∈ RegularAlgorithm.partialNames μ pool t, 10 :=
             sum_le_sum fun _ _ => card_image_le.trans ((card_filter_le ..).trans ten)
         _ ≤ _ := by simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using Nat.mul_le_mul_right 10 ih

def prefixTests (μ : Sym2 (Fin n) → ℕ) (pool : Finset (Finset (Fin n))) : List PetersenVertex → ℕ
  | [] => 0
  | _::t => prefixTests μ pool t + (RegularAlgorithm.partialNames μ pool t).card*pool.card*(t.length+1)

theorem prefixTests_bound (μ : Sym2 (Fin n) → ℕ) {pool : Finset (Finset (Fin n))} (ten : pool.card ≤ 10)
    (ws : List PetersenVertex) (size : ws.length ≤ 10) : prefixTests μ pool ws ≤ ws.length*(11*10^11) := by
  induction ws with
  | nil => simp [prefixTests]
  | cons a t ih =>
    simp only [List.length_cons] at size
    have short : t.length ≤ 10 := by omega
    have h := ih short
    have parts := (partial_card μ ten t).trans (Nat.pow_le_pow_right (by decide) short)
    have step := Nat.mul_le_mul (Nat.mul_le_mul parts ten) (Nat.succ_le_succ short)
    change (RegularAlgorithm.partialNames μ pool t).card*pool.card*(t.length+1) ≤ 10^10*10*11 at step
    change prefixTests μ pool t + _ ≤ (t.length+1)*(11*10^11)
    omega

/-- Two labeling passes cover the find-first pass and construction at the
successful tuple. The final row checks both support and pentagon parity. -/
def labelingTests (μ : Sym2 (Fin n) → ℕ) (X : RegularAlgorithm.Five n) :=
  if (RegularAlgorithm.outside X).card=5 then
    let pool := RegularAlgorithm.cells X
    2*(prefixTests μ pool RegularAlgorithm.positions +
      (RegularAlgorithm.partialNames μ pool RegularAlgorithm.positions).card*(101+RegularAlgorithm.pentagons.card))
  else 0

def labelingBudget := 2*(10*(11*10^11) + 10^10*(101+10^5))

theorem labelingTests_bound (μ : Sym2 (Fin n) → ℕ) (X : RegularAlgorithm.Five n) :
    labelingTests μ X ≤ labelingBudget := by
  have length : RegularAlgorithm.positions.length = 10 := by decide
  unfold labelingTests
  split
  next admissible =>
    have ten := cells_card X admissible
    have partialChecks := prefixTests_bound μ ten _ length.le
    have parts := partial_card μ ten RegularAlgorithm.positions
    have pent : RegularAlgorithm.pentagons.card ≤ 10^5 := by
      simpa only [Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] using
        RegularAlgorithm.pentagons.card_le_univ
    rw [length] at partialChecks parts
    exact Nat.mul_le_mul_left 2 (Nat.add_le_add partialChecks (Nat.mul_le_mul parts (Nat.add_le_add_left pent 101)))
  next => exact Nat.zero_le _

def regularTests (μ : Sym2 (Fin n) → ℕ) (D : ℕ) (v : Fin n) (minCut : Finset (Fin n) → Finset (Fin n) → ℕ) :=
  let raw := LowCut.enumerate minCut D v (List.finRange n)
  let shores := RegularAlgorithm.shores raw.1
  let tuples := RegularAlgorithm.tuples shores
  raw.2 + shores.card + tuples.card + ∑ X ∈ tuples, labelingTests μ X

def regularCoefficient := 64+(2+labelingBudget)*64^5

theorem regularTests_bound (μ : Sym2 (Fin n) → ℕ) (D S : ℕ) (v : Fin n) (minCut : Finset (Fin n) → Finset (Fin n) → ℕ)
    (pos : 0 < S) (vertices : n ≤ S)
    (calls : (LowCut.enumerate minCut D v (List.finRange n)).2 ≤ 64*n^3)
    (count : (RegularAlgorithm.tuples (RegularAlgorithm.shores (LowCut.enumerate minCut D v (List.finRange n)).1)).card ≤ (64*n^2)^5) :
    regularTests μ D v minCut ≤ regularCoefficient*S^10 := by
  let raw := LowCut.enumerate minCut D v (List.finRange n)
  let A := RegularAlgorithm.shores raw.1
  let T := RegularAlgorithm.tuples A
  have card : T.card = A.card^5 := Fintype.card_piFinset_const A 5
  have small : A.card ≤ T.card := card ▸ Nat.le_self_pow (by decide) _
  have t : T.card ≤ 64^5*S^10 := count.trans (by
    calc (64*n^2)^5 ≤ (64*S^2)^5 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left vertices _)) _
         _ = _ := by ring)
  have batches : ∑ X ∈ T,labelingTests μ X ≤ T.card*labelingBudget := by
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum (s := T) (fun X _ => labelingTests_bound μ X)
  have c : raw.2 ≤ 64*S^10 := calls.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left vertices 3).trans
    (Nat.pow_le_pow_right pos (by decide))))
  have product := Nat.mul_le_mul_right labelingBudget t
  change raw.2+A.card+T.card+(∑ X ∈ T,labelingTests μ X) ≤ (64+(2+labelingBudget)*64^5)*S^10
  nlinarith only [c,small,t,batches,product]

end Overfull.V69.Algorithm
