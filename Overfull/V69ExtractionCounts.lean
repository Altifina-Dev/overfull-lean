import Overfull.V69BinaryMaximum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Removing repeated copies of one matching is a monotone decision
problem. The argument applies to any finite incidence matrix. The color
total is represented by a resource occurring in every column. -/

namespace Overfull.V69.Extraction

open Finset

variable {P M : Type*} [DecidableEq P] [DecidableEq M] [Fintype M]
variable (col : M → Finset P) (allowed : M → Prop)

def usage (x : M → ℕ) (p : P) := ∑ m, if p ∈ col m then x m else 0

def Model (y : P → ℕ) (x : M → ℕ) : Prop :=
  (∀ p, usage col x p = y p) ∧ ∀ m, 0 < x m → allowed m

def restore (m : M) (t : ℕ) (x : M → ℕ) (i : M) := x i + if i = m then t else 0

def strip (m : M) (t : ℕ) (x : M → ℕ) (i : M) := if i = m then x i - t else x i

def drop (y : P → ℕ) (m : M) (t : ℕ) (p : P) := y p - if p ∈ col m then t else 0

def Available (y : P → ℕ) (m : M) (t : ℕ) : Prop := ∀ p ∈ col m, t ≤ y p

instance (y : P → ℕ) (m : M) (t : ℕ) : Decidable (Available col y m t) :=
  inferInstanceAs (Decidable (∀ p ∈ col m, t ≤ y p))

theorem usage_restore (m : M) (t : ℕ) (x : M → ℕ) (p : P) :
    usage col (restore m t x) p = usage col x p + if p ∈ col m then t else 0 := by
  unfold usage restore
  simp_rw [ite_add_zero]
  rw [sum_add_distrib]
  congr 1
  calc
    _ = ∑ i : M, if i=m then (if p ∈ col m then t else 0) else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases h : i = m <;> simp [h]
    _ = _ := by simp

theorem restore_model {y : P → ℕ} {m : M} {t : ℕ} {x : M → ℕ} (a : allowed m)
    (fits : Available col y m t) (hx : Model col allowed (drop col y m t) x) :
    Model col allowed y (restore m t x) := by
  constructor
  · intro p
    rw [usage_restore,hx.1]
    unfold drop
    by_cases h : p ∈ col m
    · simpa only [h,ite_true] using Nat.sub_add_cancel (fits p h)
    · simp [h]
  · intro i hi
    by_cases h : i = m
    · exact h ▸ a
    · exact hx.2 _ (by simpa [restore,h] using hi)

theorem take_iff {y : P → ℕ} {m : M} {t : ℕ} (a : allowed m) :
    (Available col y m t ∧ ∃ x, Model col allowed (drop col y m t) x) ↔
      ∃ x, Model col allowed y x ∧ t ≤ x m := by
  constructor
  · rintro ⟨fits,x,hx⟩
    exact ⟨_,restore_model col allowed a fits hx,by simp [restore]⟩
  · rintro ⟨x,hx,ht⟩
    let z := strip m t x
    have old : restore m t z = x := by
      funext i
      by_cases h : i=m <;> simp [restore,z,strip,h,Nat.sub_add_cancel ht]
    have eq (p) := usage_restore col m t z p
    simp only [old,hx.1] at eq
    refine ⟨fun p hp => ?_,z,fun p => ?_,fun i hi => ?_⟩
    · have h := eq p
      simp only [hp,ite_true] at h
      omega
    · unfold drop
      have h := eq p
      omega
    · apply hx.2
      by_cases h : i=m
      · subst i
        change 0 < (if m=m then x m-t else x m) at hi
        simp only [ite_true] at hi
        omega
      · simpa [z,strip,h] using hi

omit [DecidableEq M] in
theorem coefficient_le {y : P → ℕ} {x : M → ℕ} (hx : Model col allowed y x)
    {m : M} {p : P} (member : p ∈ col m) : x m ≤ y p := by
  rw [←hx.1]
  have h := single_le_sum (s := (univ : Finset M)) (f := fun i => if p ∈ col i then x i else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ m)
  simpa only [usage,member,ite_true] using h

end Overfull.V69.Extraction
