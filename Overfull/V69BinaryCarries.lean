import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Binary addition for the support-matching multiplicity equations in
Lemma 13.3. All vectors are enumerated by finite lists of digits. -/

namespace Overfull.V69.BinaryCarries

open Finset

/-- All vectors on `Fin n` with entries drawn from the supplied alphabet. -/
def vectors {α : Type*} (alphabet : List α) : (n : ℕ) → List (Fin n → α)
  | 0 => [Fin.elim0]
  | n+1 => (vectors alphabet n).flatMap (fun tail => alphabet.map (fun head => Fin.cons head tail))

theorem mem_vectors {α : Type*} {alphabet : List α} {n : ℕ} (f : Fin n → α)
    (allowed : ∀ i, f i ∈ alphabet) : f ∈ vectors alphabet n := by
  induction n with
  | zero =>
    have eq : f = Fin.elim0 := funext fun i => i.elim0
    simp [vectors,eq]
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨Fin.tail f,ih (Fin.tail f) (fun i => allowed i.succ),List.mem_map.mpr ?_⟩
    exact ⟨f 0,allowed 0,Fin.cons_self_tail f⟩

theorem length_vectors {α : Type*} (alphabet : List α) (n : ℕ) :
    (vectors alphabet n).length = alphabet.length ^ n := by
  induction n with
  | zero => simp [vectors]
  | succ n ih =>
    simp [vectors,List.length_flatMap,ih,pow_succ]

variable {p d : ℕ}

/-- The zero-one matrix is represented by listing the active columns of each row. -/
def rowSum (A : Fin p → Finset (Fin d)) (x : Fin d → ℕ) (i : Fin p) : ℕ :=
  ∑ j ∈ A i, x j

abbrev Digits (d : ℕ) := Fin d → Fin 2
abbrev Carry (p d : ℕ) := Fin p → Fin (d+1)

def low (x : Fin d → ℕ) : Digits d := fun j => ⟨x j % 2, Nat.mod_lt _ (by decide)⟩

def join (u : Digits d) (x : Fin d → ℕ) : Fin d → ℕ := fun j => (u j).val + 2*x j

theorem join_halves (x : Fin d → ℕ) : join (low x) (fun j => x j/2) = x := by
  funext j
  simp [join,low,Nat.mod_add_div]

theorem row_join (A : Fin p → Finset (Fin d)) (u : Digits d) (x : Fin d → ℕ) (i : Fin p) :
    rowSum A (join u x) i = rowSum A (fun j => (u j).val) i + 2*rowSum A x i := by
  simp [rowSum,join,sum_add_distrib,mul_sum]

def next (A : Fin p → Finset (Fin d)) (k : Carry p d) (u : Digits d) : Carry p d := fun i =>
  ⟨((k i).val + rowSum A (fun j => (u j).val) i)/2, by
    have le : rowSum A (fun j => (u j).val) i ≤ d := calc
      _ ≤ ∑ _j ∈ A i, 1 := sum_le_sum (fun j _ => Nat.le_of_lt_succ (u j).isLt)
      _ ≤ d := by simpa using card_le_univ (A i)
    have h := (k i).isLt
    omega⟩

def allowed (A : Fin p → Finset (Fin d)) (b : Fin p → ℕ) (k : Carry p d) (u : Digits d) : Prop :=
  ∀ i, ((k i).val + rowSum A (fun j => (u j).val) i)%2 = b i%2

instance (A : Fin p → Finset (Fin d)) (b : Fin p → ℕ) (k : Carry p d) (u : Digits d) :
    Decidable (allowed A b k u) := Fintype.decidableForallFintype

def Fits (A : Fin p → Finset (Fin d)) (b : Fin p → ℕ) (k : Carry p d) (x : Fin d → ℕ) : Prop :=
  ∀ i, (k i).val + rowSum A x i = b i

theorem digit_step (A : Fin p → Finset (Fin d)) (b : Fin p → ℕ) (k : Carry p d)
    (u : Digits d) (x : Fin d → ℕ) :
    Fits A b k (join u x) ↔ allowed A b k u ∧ Fits A (fun i => b i/2) (next A k u) x := by
  constructor
  · intro h
    constructor <;> intro i <;> have hi := h i <;> rw [row_join] at hi
    · omega
    · change ((k i).val + rowSum A (fun j => (u j).val) i)/2 + rowSum A x i = b i/2
      omega
  · rintro ⟨digit,rest⟩ i
    have h₁ := digit i
    have h₂ := rest i
    change ((k i).val + rowSum A (fun j => (u j).val) i)/2 + rowSum A x i = b i/2 at h₂
    rw [row_join]
    omega

end Overfull.V69.BinaryCarries
