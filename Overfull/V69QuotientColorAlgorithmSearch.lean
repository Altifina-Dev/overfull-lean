import Overfull.V69QuotientColorAlgorithmResources

/-! Count the binary-search probes used when extracting the bounded-cover coloring.
Every residual search uses the preceding residual color total as its upper endpoint. -/

namespace Overfull.V69.QuotientColor

open Finset Cover Extraction

variable {n : ℕ}

/-- The extraction algorithm with a counter for binary search positions, including a
position whose test stops after checking the current upper endpoint. -/
def countedExtraction (s : ℕ) (y : Option (Pair n) → ℕ) :
    List (Row n) → List (Row n × ℕ) × ℕ
  | [] => ([],0)
  | M :: tail =>
    let t := maximum (mayTake column (residualTest n s) y M) (y none)
    let rest := countedExtraction s (drop column y M t) tail
    ((M,t)::rest.1,(y none).size+rest.2)

theorem countedExtraction_spec (s : ℕ) (y : Option (Pair n) → ℕ) (rows : List (Row n)) :
    (countedExtraction s y rows).1 = extract column none (residualTest n s) y rows ∧
    (countedExtraction s y rows).2 ≤ rows.length * (y none).size := by
  induction rows generalizing y with
  | nil => simp [countedExtraction,extract]
  | cons M tail ih =>
    let t := maximum (mayTake column (residualTest n s) y M) (y none)
    let z := drop column y M t
    have I := ih z
    have le : z none ≤ y none := Nat.sub_le ..
    refine ⟨congrArg (List.cons (M,t)) I.1,?_⟩
    change (y none).size + (countedExtraction s z tail).2 ≤ (tail.length+1)*(y none).size
    rw [Nat.add_mul,one_mul,Nat.add_comm]
    exact Nat.add_le_add_right (I.2.trans (Nat.mul_le_mul_left _ (Nat.size_le_size le))) _

/-- At most one bounded-witness scan precedes extraction, and at most one is needed per
subsequent probe. The right side is a polynomial in n and the binary length of D for fixed H. -/
theorem witness_scans (μ : Pair n → ℕ) (D s H : ℕ) (small : s ≤ H) :
    (1+(countedExtraction s (data μ D) (rowsFor μ s)).2)*(shortLists n (3*s-1)).length ≤
    (1+listBound (n*n) H * D.size)*listBound n (3*H-1) := by
  have count := (countedExtraction_spec s (data μ D) (rowsFor μ s)).2
  have len : (rowsFor μ s).length ≤ listBound (n*n) H :=
    (List.length_filter_le ..).trans ((cover_row_candidates_le ..).trans (listBound_mono le_rfl small))
  apply Nat.mul_le_mul
  · exact Nat.add_le_add_left (count.trans (Nat.mul_le_mul_right _ len)) _
  · exact (cover_witness_tests_le ..).trans (listBound_mono le_rfl (by omega))

theorem witness_order {s H : ℕ} (small : s ≤ H) (L : List (Fin n)) (mem : L ∈ shortLists n (3*s-1)) :
    L.length ≤ 3*H-1 :=
  (mem_shortLists L).mp mem |>.2.trans (by omega)

end Overfull.V69.QuotientColor
