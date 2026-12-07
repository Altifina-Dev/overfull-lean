import Overfull.V69IntervalCapacity
import Overfull.V69QuotientColorEnlargement

/-! Greedy repair of the entire list of parallel classes from the
reserve. The number of new runs is at most the length of the list. -/

namespace Overfull.V69.QuotientColor

open Finset Cover Intervals

variable {n : ℕ}

def repair (L : Runs (Row n)) (need : Pair n → ℕ) : List (Pair n) → Runs (Row n)
  | [] => L
  | p :: ps => fit p (need p) (repair L need ps)

def budget (L : Runs (Row n)) (need : Pair n → ℕ) (u : Fin n) :=
  ∑ v, (copies s(u,v) L+need s(u,v))

theorem repair_size (L : Runs (Row n)) (need : Pair n → ℕ) (ps : List (Pair n)) :
    width (repair L need ps) = width L ∧ (repair L need ps).length ≤ L.length+ps.length ∧
    ((∀ w ∈ L, matching w.1) → ∀ w ∈ repair L need ps, matching w.1) := by
  induction ps with
  | nil => simp [repair]
  | cons p ps ih =>
    obtain ⟨eq,sz,_,ok⟩ := fit_spec p (need p) (repair L need ps)
    refine ⟨eq.trans ih.1,sz.trans ?_,fun h => ok (ih.2.2 h)⟩
    simp only [List.length_cons]
    omega

theorem repair_copies (L : Runs (Row n)) (need : Pair n → ℕ)
    (room : ∀ a b, 0 < need s(a,b) →
      need s(a,b)+budget L need a+budget L need b ≤ width L) (ps : List (Pair n)) (uniq : ps.Nodup) :
    ∀ q, copies q (repair L need ps) = copies q L + if q ∈ ps then need q else 0 := by
  induction ps with
  | nil => simp [repair]
  | cons p ps ih =>
    obtain ⟨new,uniq'⟩ := List.nodup_cons.mp uniq
    let T := repair L need ps
    have old := ih uniq'
    have occ (u : Fin n) : mass (fun M => if touches u M then 1 else 0) T ≤ budget L need u := by
      apply (touch_mass_le_sum u T).trans
      apply sum_le_sum
      intro v _
      change copies s(u,v) (repair L need ps) ≤ _
      rw [old]
      split <;> omega
    have can : need p ≤ supply (free p) T := by
      by_cases pos : 0 < need p
      · induction p using Sym2.inductionOn with
        | _ a b =>
          have available := reserve_capacity a b T
          have size : width T = width L := (repair_size L need ps).1
          have da := occ a
          have db := occ b
          have e := room a b pos
          omega
      · omega
    intro q
    change copies q (fit p (need p) T) = _
    rw [(fit_spec ..).2.2.1, min_eq_left can]
    change copies q (repair L need ps)+_ = _
    rw [old]
    by_cases same : q=p
    · subst q; simp [new]
    · simp [same]

end Overfull.V69.QuotientColor
