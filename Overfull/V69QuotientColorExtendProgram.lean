import Overfull.V69QuotientColorPaint
import Overfull.V69QuotientColorPositions
import Overfull.V69QuotientColorReserve

/-! The executable large-order branch. All weights, tentative copy
counts, forbidden-color queries and reserve updates use binary runs. -/

namespace Overfull.V69.QuotientColor

open Finset Cover Intervals

variable {n s : ℕ}

def needed (front painted : Runs (Row n)) (ν : Pair n → ℕ) (p : Pair n) :=
  copies p front+ν p-copies p painted

def complete (front reserve : Runs (Row n)) (r : ℕ) (pos : Fin n → Fin s) (ν : Pair n → ℕ) :=
  let painted := initial front r pos ν
  let demand := needed front painted ν
  positiveRows (painted ++ repair reserve demand (pairs n))

def extendStar (μ : Pair n → ℕ) (D r k : ℕ) (S : Finset (Fin n)) (L : Runs (Row n)) :=
  let blocks := splitAt (slots k S*r) L
  let pos := positions k D r S blocks.1
  complete blocks.1 blocks.2 r pos (innerWeights μ Sᶜ)

theorem complete_length (front reserve : Runs (Row n)) (r : ℕ) (pos : Fin n → Fin s) (ν : Pair n → ℕ) :
    (complete front reserve r pos ν).length ≤ front.length+reserve.length+3*n*n := by
  let P := initial front r pos ν
  let R := repair reserve (needed front P ν) (pairs n)
  have f : P.length ≤ front.length+2*n*n := (initial_size ..).2
  have t : R.length ≤ reserve.length+(pairs n).length := (repair_size ..).2.1
  have size := (List.dedup_sublist (BoundedOrder.pairs n)).length_le
  have cardinal : (BoundedOrder.pairs n).length = n*n := by simp [BoundedOrder.pairs,List.length_flatMap]
  have z : (pairs n).length ≤ n*n := size.trans_eq cardinal
  change (List.filter _ (P++R)).length ≤ _
  apply (List.length_filter_le ..).trans
  rw [List.length_append,show 3*n*n=2*n*n+n*n by ring]
  omega

theorem extendStar_length (μ : Pair n → ℕ) (D r k : ℕ) (S : Finset (Fin n)) (L : Runs (Row n)) :
    (extendStar μ D r k S L).length ≤ L.length+1+3*n*n := by
  apply (complete_length ..).trans
  exact Nat.add_le_add_right (split_spec L _).2.2 _

end Overfull.V69.QuotientColor
