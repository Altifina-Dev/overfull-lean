import Overfull.V64MarkedWalks

/-! Splitting a bundle between two color groups, and transferring one
copy on each selected pair in the direction specified by its shared mark. -/

namespace Overfull.V64.Marking

open Finset
open scoped Classical BigOperators

/-- A positive mark authorizes a gain in the first group. -/
def firstCount (q : ℕ) (positive moved : Bool) : ℕ :=
  if positive then q/2 + (if moved then 1 else 0)
  else (q+1)/2 - (if moved then 1 else 0)

theorem initial_pair (q s : ℕ) (h : q ≤ 2*s) (positive : Bool) :
    firstCount q positive false ≤ s ∧ q - firstCount q positive false ≤ s ∧
      firstCount q positive false + (q - firstCount q positive false) = q := by
  cases positive <;> simp [firstCount] <;> omega

theorem corrected_pair (q s : ℕ) (lo : 0 < q) (hi : q < 2*s) (positive moved : Bool) :
    let a := firstCount q positive moved
    let b := q-a
    a+b = q ∧ a ≤ s ∧ b ≤ s ∧ q ≤ 2*a+2 ∧ 2*a ≤ q+2 ∧ q ≤ 2*b+2 ∧ 2*b ≤ q+2 := by
  cases positive <;> cases moved <;> simp [firstCount] <;> omega

def goodCount (s n : ℕ) : Prop := if s = 1 then n = 1 else 0 < n ∧ n < s

theorem possible_good_mark {q s : ℕ} (lo : 0 < q) (hi : q < 2*s) (first : Bool) :
    ∃ positive, goodCount s (if first then firstCount q positive false
      else q - firstCount q positive false) := by
  by_contra! bad
  have p := bad true
  have n := bad false
  cases first <;> by_cases hs : s = 1 <;> simp [firstCount, goodCount, hs] at p n <;> omega

variable {I : Type*} [Fintype I]

noncomputable def initialDegree (S : Finset I) (q : I → ℕ) (ω : I → Bool) : ℝ :=
  ∑ e ∈ S, (firstCount (q e) (ω e) false : ℝ)

theorem initialDegree_mean (S : Finset I) (q : I → ℕ) :
    (𝔼 ω, initialDegree S q ω) = (∑ e ∈ S, (q e : ℝ))/2 := by
  have fair (e : I) : (𝔼 ω : I → Bool, (if ω e = false then (1:ℝ) else 0)) = 1/2 := by
    simpa [survives] using survival_mean ({e} : Finset I) (fun _ => {false})
  have row (e : I) : (𝔼 ω : I → Bool, (firstCount (q e) (ω e) false : ℝ)) = (q e : ℝ)/2 := by
    have eq (ω : I → Bool) : (firstCount (q e) (ω e) false : ℝ) =
        (q e/2 : ℕ) + (q e % 2 : ℕ)*(if ω e = false then (1:ℝ) else 0) := by
      cases hb : ω e
      · simp only [firstCount, Bool.false_eq_true, ↓reduceIte,
          Nat.sub_zero, mul_one]
        exact_mod_cast (show (q e+1)/2 = q e/2 + q e%2 by omega)
      · simp [firstCount]
    simp_rw [eq]
    rw [expect_add_distrib, Fintype.expect_const, ← mul_expect, fair]
    have div := Nat.mod_add_div (q e) 2
    have qeq : ((q e % 2 : ℕ) : ℝ) + 2*((q e/2 : ℕ) : ℝ) = q e := by exact_mod_cast div
    linarith
  unfold initialDegree
  rw [expect_sum_comm]
  simp_rw [row, div_eq_mul_inv]
  rw [sum_mul]

omit [Fintype I] in
theorem initialDegree_change (S : Finset I) (q : I → ℕ) :
    BoundedChanges (initialDegree S q) (fun i => if i ∈ S then 1 else 0) := by
  intro i x y off
  have single (e : I) : |(firstCount (q e) (x e) false : ℝ) -
      firstCount (q e) (y e) false| ≤ (if i = e then (1:ℝ) else 0) := by
    by_cases h : i = e
    · subst e
      have up : (((q i+1)/2 : ℕ) : ℝ) ≤ (q i/2 : ℕ) + (1:ℝ) := by
        exact_mod_cast (show (q i+1)/2 ≤ q i/2+1 by omega)
      have down : ((q i/2 : ℕ) : ℝ) ≤ ((q i+1)/2 : ℕ) := by
        exact_mod_cast (show q i/2 ≤ (q i+1)/2 by omega)
      cases h₁ : x i <;> cases h₂ : y i
        <;> simp only [firstCount, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero, abs_le]
        <;> constructor <;> linarith
    · simp [off e (Ne.symm h), h]
  unfold initialDegree
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa [eq_comm] using sum_le_sum (s := S) (fun e _ => single e)

end Overfull.V64.Marking
