import Overfull.V69QuotientColorAlgorithmPositionWork

/-! Charges on the successful interval-extension branch. The first split, paint, lookups,
demand calculation and reserve scans use the exact starts and run lists from the executable. -/

namespace Overfull.V69.QuotientColor.Work

open Finset Cover Intervals

variable {n : ℕ}

def intervalCharge (μ : Pair n → ℕ) (D r k : ℕ) (S : Finset (Fin n)) (L : Runs (Row n)) :=
  let cut := slots k S*r
  let F := (splitAt cut L).1
  let R := (splitAt cut L).2
  let pos := positions k D r S F
  let ν := innerWeights μ Sᶜ
  let P := initial F r pos ν
  let ps := pairs n
  let repairPass := countedRepair R (needed F P ν) ps
  let pass := (countedPaint F r pos ν ps).2+repairPass.2+ps.length*(F.length+P.length)
  let lookups := (paintWithPositions F r (countedPosition k D r S F) ν ps).2
  splitVisits cut L + pass + lookups + P.length + (P.length+repairPass.1.length)

def intervalMajorant (n k H B : ℕ) :=
  let b := B+1
  let m := n*n
  let pass := b+m*(6*(b+2*m+2))+m*(b+m)+m*(b+(b+2*m))
  let lookups := m*(2*((n+k*H+1)*(n*(3*(b+2)))))
  B+pass+lookups+(b+2*m)+((b+2*m)+(b+m))

theorem intervalCharge_le (μ : Pair n → ℕ) (D r k : ℕ) (S : Finset (Fin n)) (L : Runs (Row n))
    {H B : ℕ} (cover : S.card ≤ H) (runs : L.length ≤ B) :
    intervalCharge μ D r k S L ≤ intervalMajorant n k H B := by
  let cut := slots k S*r
  let F := (splitAt cut L).1
  let R := (splitAt cut L).2
  let pos := positions k D r S F
  let ν := innerWeights μ Sᶜ
  let P := initial F r pos ν
  let ps := pairs n
  have split : F.length+R.length ≤ L.length+1 := (split_spec L cut).2.2
  have f : F.length ≤ B+1 := by omega
  have g : R.length ≤ B+1 := by omega
  have p : P.length ≤ (B+1)+2*(n*n) := (initial_size F r pos ν).2.trans
    (by rw [Nat.mul_assoc]; exact Nat.add_le_add_right f _)
  have size : ps.length ≤ n*n := (List.dedup_sublist (BoundedOrder.pairs n)).length_le.trans_eq
    (BoundedOrder.dimensions (fun _ : Pair n => 0)).1
  have rr : (countedRepair R (needed F P ν) ps).1.length ≤ (B+1)+n*n := by
    rw [(countedRepair_spec ..).1]
    exact (repair_size ..).2.1.trans (Nat.add_le_add g size)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    ((splitVisits_le L cut).trans runs) (extension_sweeps F R r pos ν f g))
    (placement_window_visits F k D r S ν cover f)) p) (Nat.add_le_add p rr)

end Overfull.V69.QuotientColor.Work
