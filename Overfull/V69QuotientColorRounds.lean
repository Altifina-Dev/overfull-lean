import Overfull.V69QuotientColorWindows

/-! Give each pair inside U an initial segment of the round containing
its two positions. At every color these candidate pairs form a matching. -/

namespace Overfull.V69.QuotientColor

open Finset Cover Intervals

variable {n s : ℕ}

def roundOf (pos : Fin n → Fin s) : Pair n → Fin s :=
  Sym2.lift ⟨fun a b => pos a+pos b,fun _ _ => add_comm ..⟩

def innerWeights (μ : Pair n → ℕ) (U : Finset (Fin n)) (p : Pair n) :=
  if p.toFinset ⊆ U then μ p else 0

def assigned (r : ℕ) (pos : Fin n → Fin s) (ν : Pair n → ℕ) (p : Pair n) :=
  Ico ((roundOf pos p).val*r) ((roundOf pos p).val*r+ν p)

theorem inner_mk (μ : Pair n → ℕ) (U : Finset (Fin n)) (a b : Fin n) :
    innerWeights μ U s(a,b) = if a ∈ U ∧ b ∈ U then μ s(a,b) else 0 := by
  have pair : s(a,b).toFinset = {a,b} := by ext x; simp [Sym2.mem_toFinset,Sym2.mem_iff]
  have iff : ({a,b} : Finset (Fin n)) ⊆ U ↔ a ∈ U ∧ b ∈ U := by
    rw [insert_subset_iff,singleton_subset_iff]
  simp only [innerWeights,pair,iff]

theorem inner_le (μ : Pair n → ℕ) (U : Finset (Fin n)) {r : ℕ}
    (cap : ∀ a ∈ U, ∀ b ∈ U, μ s(a,b) ≤ r) (p : Pair n) : innerWeights μ U p ≤ r := by
  induction p using Sym2.inductionOn with
  | _ a b =>
    rw [inner_mk]
    split <;> grind

theorem assigned_bounds (r : ℕ) (pos : Fin n → Fin s) (ν : Pair n → ℕ) (p)
    (cap : ν p ≤ r) : (roundOf pos p).val*r+ν p ≤ s*r := calc
  _ ≤ (roundOf pos p).val*r+r := Nat.add_le_add_left cap _
  _ = ((roundOf pos p).val+1)*r := (Nat.succ_mul ..).symm
  _ ≤ _ := Nat.mul_le_mul_right _ (roundOf pos p).isLt

private theorem index_unique {a b i r : ℕ} (a₀ : a*r ≤ i) (a₁ : i < a*r+r)
    (b₀ : b*r ≤ i) (b₁ : i < b*r+r) : a=b := by
  rcases lt_trichotomy a b with h|h|h
  · have ineq := Nat.mul_le_mul_right r h
    rw [Nat.succ_mul] at ineq
    omega
  · exact h
  · have ineq := Nat.mul_le_mul_right r h
    rw [Nat.succ_mul] at ineq
    omega

theorem assigned_matching (μ : Pair n → ℕ) (U : Finset (Fin n)) (r : ℕ)
    (pos : Fin n → Fin s) (inj : Set.InjOn pos U)
    (cap : ∀ a ∈ U, ∀ b ∈ U, μ s(a,b) ≤ r) (i : ℕ) :
    matching (univ.filter fun p => i ∈ assigned r pos (innerWeights μ U) p) := by
  intro p hp q hq v vp vq
  obtain ⟨a,rfl⟩ := Sym2.mem_iff_exists.mp vp
  obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp vq
  have P := mem_Ico.mp (mem_filter.mp hp).2
  have Q := mem_Ico.mp (mem_filter.mp hq).2
  have cp := inner_le μ U cap s(v,a)
  have cq := inner_le μ U cap s(v,b)
  change (pos v+pos a).val*r ≤ i ∧ i < (pos v+pos a).val*r+innerWeights μ U s(v,a) at P
  change (pos v+pos b).val*r ≤ i ∧ i < (pos v+pos b).val*r+innerWeights μ U s(v,b) at Q
  have eq : pos v+pos a = pos v+pos b := Fin.ext (index_unique P.1 (by omega) Q.1 (by omega))
  have va : v ∈ U ∧ a ∈ U := by
    by_contra h
    rw [inner_mk,ite_eq_right h] at P
    omega
  have vb : v ∈ U ∧ b ∈ U := by
    by_contra h
    rw [inner_mk,ite_eq_right h] at Q
    omega
  rw [inj va.2 vb.2 (add_left_cancel eq)]

end Overfull.V69.QuotientColor
