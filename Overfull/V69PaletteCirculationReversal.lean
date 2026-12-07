import Overfull.V69PaletteCycleCovers
import Mathlib.Data.Fintype.EquivFin

/-! The two reversed cycle covers per label in Lemma 5.3. -/

namespace Overfull.V69.Palette.Circulation
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

/-- If the sum of the directed graphs for all labels is balanced and
every label contributes degree at most two at each end, adding at most
two reversed arcs per label and ordered pair balances every unordered
pair. The added arcs preserve the imbalance of each single label. -/
theorem reversed_covers (H : Fin r → V → V → ℕ)
    (low : ∀ i x, ∑ y, H i x y ≤ 2)
    (balanced : ∀ x, ∑ i, ∑ y, H i x y = ∑ i, ∑ y, H i y x) :
    ∃ M : Fin r → V → V → ℕ,
      (∀ i x y, M i x y ≤ 4) ∧
      (∀ i x, (∑ y, M i x y) + ∑ y, H i y x = (∑ y, M i y x) + ∑ y, H i x y) ∧
      (∀ x y, ∑ i, M i x y = ∑ i, M i y x) ∧
      (∀ x y, x ≠ y → (∀ i, H i x y = 0 ∧ H i y x = 0) → ∀ i, M i x y = 0) := by
  let A (x y : V) := ∑ i, H i x y
  let gap (x : V) := 2*r - ∑ y, A x y
  let P (x y : V) := A x y + (if x=y then gap x else 0)
  have size (x : V) : ∑ y, A x y ≤ 2*r := by
    dsimp [A]
    rw [sum_comm]
    simpa [Nat.mul_comm] using sum_le_sum (s := univ) (fun i _ => low i x)
  have bal (x : V) : ∑ y, A x y = ∑ y, A y x := by
    dsimp [A]; rw [sum_comm,sum_comm (f := fun y i => H i y x)]; exact balanced x
  have rows (x : V) : ∑ y, P x y = 2*r := by
    simp only [P,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,gap]
    have := size x
    omega
  have cols (x : V) : ∑ y, P y x = 2*r := by
    simp only [P,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,←bal,gap]
    have := size x
    omega
  obtain ⟨perm,permCount⟩ := cycle_covers (2*r) P rows cols
  let e : Fin r × Bool ≃ Fin (2*r) := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  let D (i : Fin r) (x y : V) := ∑ b : Bool, if perm (e (i,b)) x=y then 1 else 0
  have allD (x y : V) : ∑ i, D i x y = P x y := by
    rw [permCount,←e.sum_comp (fun j => if perm j x=y then (1:ℕ) else 0),Fintype.sum_prod_type]
  have dout (i : Fin r) (x : V) : ∑ y, D i x y = 2 := by
    dsimp only [D]; rw [sum_comm]; simp
  have din (i : Fin r) (x : V) : ∑ y, D i y x = 2 := by
    dsimp only [D]
    rw [sum_comm]
    simp only [←Equiv.eq_symm_apply,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,
      Fintype.card_bool]
    decide
  let M (i : Fin r) (x y : V) := H i x y + D i y x
  refine ⟨M,?_,?_,?_,?_⟩
  · intro i x y
    have left := (single_le_sum (s := univ) (fun z _ => Nat.zero_le (H i x z)) (mem_univ y)).trans (low i x)
    have right := single_le_sum (s := univ) (fun z _ => Nat.zero_le (D i y z)) (mem_univ x)
    rw [dout] at right
    exact Nat.add_le_add left right
  · intro i x
    simp [M,sum_add_distrib,din,dout]
    omega
  · intro x y
    simp only [M,sum_add_distrib,allD,P]
    change A x y + (A y x + _) = A y x + (A x y + _)
    by_cases eq : x=y
    · subst y; rfl
    · simp [eq,Ne.symm eq,Nat.add_comm]
  · intro x y diff none i
    have no : P y x = 0 := by
      simp [P,A,diff.symm,fun j => (none j).2]
    have zero := (sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (D j y x))).mp
      ((allD y x).trans no) i (mem_univ _)
    simp [M,(none i).1,zero]

end Overfull.V69.Palette.Circulation
