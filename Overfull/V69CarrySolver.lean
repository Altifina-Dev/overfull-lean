import Overfull.V69BinaryCarries
import Mathlib.Data.Nat.Size

/-! The finite table for Lemma 13.3. Each bit position materializes one
entry per carry vector. A successful entry stores the matching counts
reconstructed by its digit choice and the successful successor entry. -/

namespace Overfull.V69.BinaryCarries

variable {p d : ℕ}

abbrev Table (p d : ℕ) := List (Carry p d × Option (Fin d → ℕ))

def read (k : Carry p d) : Table p d → Option (Fin d → ℕ)
  | [] => none
  | (key,answer) :: tail => if key = k then answer else read k tail

private theorem read_map (keys : List (Carry p d)) (k : Carry p d)
    (entry : Carry p d → Option (Fin d → ℕ)) (mem : k ∈ keys) :
    read k (keys.map fun c => (c, entry c)) = entry k := by
  induction keys with
  | nil => simp at mem
  | cons c cs ih =>
    by_cases h : c = k
    · simp [read,h]
    · simp only [List.map_cons,read,h,ite_false]
      exact ih (by simpa [Ne.symm h] using mem)

def allCarries (p d : ℕ) := vectors (List.finRange (d+1)) p

def allDigits (d : ℕ) := vectors (List.finRange 2) d

private theorem fullCarry (k : Carry p d) : k ∈ allCarries p d :=
  mem_vectors k (by simp)

private theorem fullDigit (u : Digits d) : u ∈ allDigits d :=
  mem_vectors u (by simp)

def entryStep (A : Fin p → Finset (Fin d)) (b : Fin p → ℕ) (upper : Table p d)
    (k : Carry p d) (u : Digits d) : Option (Fin d → ℕ) :=
  if allowed A b k u then (read (next A k u) upper).map (join u) else none

def solveTable (A : Fin p → Finset (Fin d)) : ℕ → (Fin p → ℕ) → Table p d
  | 0, b => (allCarries p d).map fun k =>
      (k, if ∀ i, (k i).val = b i then some (fun _ => 0) else none)
  | t+1, b =>
      let upper := solveTable A t (fun i => b i/2)
      (allCarries p d).map fun k => (k,(allDigits d).findSome? (entryStep A b upper k))

def solution (A : Fin p → Finset (Fin d)) (bits : ℕ) (b : Fin p → ℕ)
    (k : Carry p d) (x : Fin d → ℕ) : Prop :=
  Fits A b k x ∧ ∀ j, x j < 2^bits

theorem solve_spec (A : Fin p → Finset (Fin d)) (bits : ℕ) (b : Fin p → ℕ) (k : Carry p d) :
    (∀ x, read k (solveTable A bits b) = some x → solution A bits b k x) ∧
    (∀ x, solution A bits b k x → (read k (solveTable A bits b)).isSome) := by
  induction bits generalizing b k with
  | zero =>
    simp only [solveTable,read_map _ _ _ (fullCarry k)]
    constructor
    · intro x found
      split at found
      next h =>
        cases found
        exact ⟨fun i => by simpa [rowSum] using h i, by simp⟩
      next => contradiction
    · rintro x ⟨fits,bound⟩
      have zero : x = fun _ => 0 := funext (fun j => by have hj := bound j; simpa using hj)
      subst x
      have eq : ∀ i, (k i).val = b i := fun i => by simpa [rowSum] using fits i
      simp [eq]
  | succ t ih =>
    let high := solveTable A t (fun i => b i/2)
    change (∀ x, read k ((allCarries p d).map fun h =>
        (h,(allDigits d).findSome? (entryStep A b high h))) = some x → _) ∧ _
    simp only [solveTable,read_map _ _ _ (fullCarry k)]
    constructor
    · intro x found
      obtain ⟨u,_,ok⟩ := List.exists_of_findSome?_eq_some found
      unfold entryStep at ok
      split at ok
      next digit =>
        obtain ⟨y,prev,rfl⟩ := Option.map_eq_some_iff.mp ok
        obtain ⟨fits,bound⟩ := (ih _ _).1 y prev
        refine ⟨(digit_step ..).2 ⟨digit,fits⟩,fun j => ?_⟩
        have small := (u j).isLt
        have hj := bound j
        simp only [join,pow_succ]
        omega
      next => contradiction
    · rintro x ⟨fits,bound⟩
      let u := low x
      let y := fun j => x j/2
      have glue : join u y = x := join_halves x
      have both := (digit_step A b k u y).1 (glue ▸ fits)
      have small (j) : y j < 2^t := by
        have hj := bound j
        rw [pow_succ] at hj
        dsimp only [y]
        omega
      have prev := (ih _ _).2 y ⟨both.2,small⟩
      exact List.findSome?_isSome_iff.mpr ⟨u,fullDigit u,by simpa [entryStep,both.1] using prev⟩

/-- At each bit there are exactly this many carry/digit combinations before
pruning. The bound is independent of the magnitudes of the capacities. -/
theorem tests_per_position (p d : ℕ) :
    (allCarries p d).length * (allDigits d).length = (d+1)^p * 2^d := by
  simp [allCarries,allDigits,length_vectors]

def solve (A : Fin p → Finset (Fin d)) (b : Fin p → ℕ) (D : ℕ) : Option (Fin d → ℕ) :=
  read (fun _ => 0) (solveTable A D.size b)

theorem solve_iff (A : Fin p → Finset (Fin d)) (b : Fin p → ℕ) (D : ℕ)
    (cap : ∀ x : Fin d → ℕ, (∀ i, rowSum A x i = b i) → ∀ j, x j ≤ D) :
    (solve A b D).isSome ↔ ∃ x : Fin d → ℕ, ∀ i, rowSum A x i = b i := by
  have spec := solve_spec A D.size b (fun _ => 0)
  constructor
  · intro ok
    obtain ⟨x,eq⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨x,fun i => by simpa using (spec.1 x eq).1 i⟩
  · rintro ⟨x,hx⟩
    exact spec.2 x ⟨fun i => by simpa using hx i,
      fun j => (cap x hx j).trans_lt (Nat.lt_size_self D)⟩

end Overfull.V69.BinaryCarries
