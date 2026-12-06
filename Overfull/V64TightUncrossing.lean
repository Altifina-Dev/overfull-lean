import Overfull.V64Obstructions
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! The tight-set inequalities in the capacity augmentation argument.
Every count ranges over labeled edge copies. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [DecidableEq V] [Fintype E] (G : Multigraph V E)

def internal (X : Finset V) (e : E) : ℕ :=
  if (G.ends e).1 ∈ X ∧ (G.ends e).2 ∈ X then 1 else 0

def endsIn (X : Finset V) (e : E) : ℕ :=
  (if (G.ends e).1 ∈ X then 1 else 0) + (if (G.ends e).2 ∈ X then 1 else 0)

theorem count_internal (X : Finset V) : G.inducedEdgeCount X = ∑ e, G.internal X e := by
  simp [inducedEdgeCount, inducedEdges, internal]
  congr 1
  ext e
  simp

theorem sum_ends (X : Finset V) : ∑ v ∈ X, G.degree v = ∑ e, G.endsIn X e := by
  classical
  have one (v : V) (e : E) :
      (if G.Incident v e then 1 else 0 : ℕ) =
        (if (G.ends e).1 = v then 1 else 0) + (if (G.ends e).2 = v then 1 else 0) := by
    have ne := G.loopless e
    unfold Incident
    split_ifs <;> grind
  calc
    _ = ∑ v ∈ X, ∑ e, if G.Incident v e then 1 else 0 := by simp [degree, incidentEdges]
    _ = ∑ e, ∑ v ∈ X, if G.Incident v e then 1 else 0 := sum_comm
    _ = _ := by simp [one, endsIn, sum_add_distrib]

private theorem two_internal_le_degrees (X : Finset V) :
    2*G.inducedEdgeCount X ≤ ∑ v ∈ X, G.degree v := by
  rw [count_internal, mul_sum, sum_ends]
  apply sum_le_sum
  intro e _
  unfold internal endsIn
  by_cases a : (G.ends e).1 ∈ X <;> by_cases b : (G.ends e).2 ∈ X <;> simp [a,b]

theorem induced_supermodular (A B : Finset V) :
    G.inducedEdgeCount A + G.inducedEdgeCount B ≤
      G.inducedEdgeCount (A ∩ B) + G.inducedEdgeCount (A ∪ B) := by
  simp only [count_internal, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  simp only [internal, mem_inter, mem_union]
  split_ifs <;> grind

private theorem difference_counts (A B : Finset V) :
    G.inducedEdgeCount A + G.inducedEdgeCount B ≤
      G.inducedEdgeCount (A \ B) + G.inducedEdgeCount (B \ A) + ∑ v ∈ A ∩ B, G.degree v := by
  simp only [count_internal, sum_ends, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  simp only [internal, endsIn, mem_inter, mem_sdiff]
  split_ifs <;> grind

theorem deficiency_on_tight_le {Δ : ℕ} (f : G.Feasible Δ) {X : Finset V} (tight : G.Tight Δ X) :
    ∑ v ∈ X, (Δ - G.degree v) ≤ Δ := by
  have plus : (X.card-1)+1 = X.card := by have := tight.1.pos; omega
  have budget := G.two_internal_le_degrees X
  rw [tight.2] at budget
  rw [sum_tsub_distrib _ (fun v _ => f.1 v)]
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
  have eq := congrArg (fun k : ℕ => Δ*k) plus
  simp only [Nat.mul_add, Nat.mul_one] at eq
  rw [Nat.mul_comm X.card Δ]
  omega

/-- Two tight odd sets which share a deficient vertex have tight union. -/
theorem tight_union_at_deficient {Δ : ℕ} (f : G.Feasible Δ) {A B : Finset V}
    (a : G.Tight Δ A) (b : G.Tight Δ B) {v : V} (va : v ∈ A) (vb : v ∈ B)
    (low : G.degree v < Δ) : G.Tight Δ (A ∪ B) := by
  have cap (S : Finset V) (odd : Odd S.card) :
      2*G.inducedEdgeCount S + Δ ≤ Δ*S.card := by
    have p : S.card-1+1 = S.card := by have := odd.pos; omega
    calc
      _ ≤ Δ*(S.card-1)+Δ := by have := f.2 S odd; omega
      _ = _ := by conv_rhs => rw [← p]; simp [Nat.mul_add]
  have eq (S : Finset V) (h : G.Tight Δ S) :
      2*G.inducedEdgeCount S + Δ = Δ*S.card := by
    have p : S.card-1+1 = S.card := by have := h.1.pos; omega
    rw [h.2]
    simpa [Nat.mul_add] using congrArg (fun k : ℕ => Δ*k) p
  have ha := eq A a
  have hb := eq B b
  have p := card_union_add_card_inter A B
  have pA : (A \ B).card + (A ∩ B).card = A.card := by
    simp
  have pB : (B \ A).card + (A ∩ B).card = B.card := by
    simpa [inter_comm] using card_sdiff_add_card_eq_card (inter_subset_left (s₁ := B) (s₂ := A))
  have parityA := a.1
  have parityB := b.1
  rw [Nat.odd_iff] at parityA parityB
  have oddI : Odd (A ∩ B).card := by
    by_contra no
    rw [Nat.odd_iff] at no
    have oa : Odd (A \ B).card := Nat.odd_iff.mpr (by omega)
    have ob : Odd (B \ A).card := Nat.odd_iff.mpr (by omega)
    have strict : (∑ x ∈ A ∩ B, G.degree x) < (A ∩ B).card * Δ := by
      simpa using sum_lt_sum (s := A ∩ B) (fun u _ => f.1 u) ⟨v,mem_inter.mpr ⟨va,vb⟩,low⟩
    have eqA := congrArg (fun k : ℕ => Δ*k) pA
    have eqB := congrArg (fun k : ℕ => Δ*k) pB
    simp only [Nat.mul_add] at eqA eqB
    rw [Nat.mul_comm (A ∩ B).card Δ] at strict
    have cut := G.difference_counts A B
    have ca := cap _ oa
    have cb := cap _ ob
    omega
  have oddU : Odd (A ∪ B).card := by
    rw [Nat.odd_iff] at oddI ⊢
    omega
  have count := G.induced_supermodular A B
  have total := congrArg (fun k : ℕ => Δ*k) p
  simp only [Nat.mul_add] at total
  have ci := cap _ oddI
  have cu := cap _ oddU
  have equality : 2*G.inducedEdgeCount (A ∪ B) + Δ = Δ*(A ∪ B).card := by omega
  have pU : (A ∪ B).card-1+1 = (A ∪ B).card := by have := oddU.pos; omega
  have eu := congrArg (fun k : ℕ => Δ*k) pU
  simp only [Nat.mul_add, Nat.mul_one] at eu
  exact ⟨oddU, by omega⟩

end Overfull.V64.Multigraph
