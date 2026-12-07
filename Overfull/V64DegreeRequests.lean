import Overfull.V64EdgeDivision
import Mathlib.Data.Fintype.EquivFin

/-! Pairing all unit requests, with parity in an ordinary graph and
opposite reversed signs in a bipartite graph. -/

namespace Overfull.V64.Marking

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

abbrev Ticket (g : V → ℤ) := Σ x, Fin (g x).natAbs

/-- Every request for a given vertex has the same sign. -/
def requestMark (g : V → ℤ) (x : V) : Bool := decide (0 ≤ g x)

theorem ticket_count (g : V → ℤ) : Fintype.card (Ticket g) = ∑ x, (g x).natAbs := by
  simp [Ticket]

theorem ordinary_pairing (g : V → ℤ) (evenSum : Even (∑ x, g x)) :
    ∃ n : ℕ, Nonempty ((Fin n ⊕ Fin n) ≃ Ticket g) := by
  have localEq (x : V) : ((g x).natAbs : ℤ) = g x + 2*((-g x).toNat : ℤ) := by
    rw [Int.natCast_natAbs]
    rcases le_or_gt 0 (g x) with h | h
    · rw [abs_of_nonneg h]
      omega
    · rw [abs_of_neg h]
      omega
  have relation : ((Fintype.card (Ticket g) : ℕ) : ℤ) = (∑ x, g x) + 2*(∑ x, ((-g x).toNat : ℤ)) := by
    rw [ticket_count, Nat.cast_sum]
    simp_rw [localEq, sum_add_distrib, mul_sum]
  obtain ⟨z, hz⟩ := evenSum
  let t := Fintype.card (Ticket g)
  have eq : t/2 + t/2 = t := by dsimp [t]; omega
  exact ⟨t/2, ⟨Fintype.equivOfCardEq (by simpa only [Fintype.card_sum, Fintype.card_fin] using eq)⟩⟩

/-- After reversing signs on one side, paired requests have opposite
signs. The equivalence includes every ticket exactly once. -/
theorem bipartite_pairing (g : V → ℤ) (shore : V → Bool)
    (balanced : (∑ x, if shore x then -g x else g x) = 0) :
    ∃ n : ℕ, ∃ E : (Fin n ⊕ Fin n) ≃ Ticket g, ∀ i,
      (requestMark g (E (.inl i)).1 != shore (E (.inl i)).1) ≠
        (requestMark g (E (.inr i)).1 != shore (E (.inr i)).1) := by
  let P (t : Ticket g) : Prop := (requestMark g t.1 != shore t.1) = true
  let val (t : Ticket g) : ℤ := if P t then 1 else -1
  have localEq (x : V) : (∑ i : Fin (g x).natAbs, val ⟨x, i⟩) =
      if shore x then -g x else g x := by
    by_cases nonneg : 0 ≤ g x <;> cases hs : shore x
      <;> simp [val, P, requestMark, abs_of_nonneg, abs_of_neg, lt_of_not_ge, *]
  have total : (∑ t, val t) = 0 := by
    rw [Fintype.sum_sigma]
    simpa only [localEq] using balanced
  let A := {t : Ticket g // P t}
  let B := {t : Ticket g // ¬P t}
  have valA (t : A) : val t.val = 1 := ite_eq_left t.property
  have valB (t : B) : val t.val = -1 := ite_eq_right t.property
  have dif : (Fintype.card A : ℤ) - (Fintype.card B : ℤ) = 0 := by
    rw [← total, ← Fintype.sum_subtype_add_sum_subtype P val]
    change _ = (∑ t : A, val t.val) + ∑ t : B, val t.val
    simp_rw [valA, valB]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    ring
  have eq : Fintype.card A = Fintype.card B := by omega
  let a := (Fintype.equivFin A).symm
  let b := a.trans (Fintype.equivOfCardEq eq)
  let E := (Equiv.sumCongr a b).trans (Equiv.sumCompl P)
  refine ⟨Fintype.card A, E, fun i => ?_⟩
  have hp := (a i).property
  have hn := (b i).property
  change (requestMark g (a i).val.1 != shore (a i).val.1) = true at hp
  change ¬(requestMark g (b i).val.1 != shore (b i).val.1) = true at hn
  change (requestMark g (a i).val.1 != shore (a i).val.1) ≠
    (requestMark g (b i).val.1 != shore (b i).val.1)
  exact fun h => hn (h.symm.trans hp)

/-- Counting all endpoints of the paired requests gives the complete
integer residual at each vertex, including a pair with identical ends. -/
theorem paired_multiplicities [DecidableEq V] (g : V → ℤ) (n : ℕ) (E : (Fin n ⊕ Fin n) ≃ Ticket g) (x : V) :
    (∑ i, ((if (E (.inl i)).1 = x then 1 else 0) +
      (if (E (.inr i)).1 = x then 1 else 0))) = (g x).natAbs := by
  let wt (t : Ticket g) : ℕ := if t.1 = x then 1 else 0
  have all : (∑ t, wt t) = (g x).natAbs := by
    rw [Fintype.sum_sigma]
    have inner (z : V) : (∑ i : Fin (g z).natAbs, wt ⟨z,i⟩) =
        if z = x then (g x).natAbs else 0 := by by_cases h : z = x <;> simp [wt, h]
    simp_rw [inner]
    simp
  have reindex := E.sum_comp wt
  rw [Fintype.sum_sum_type, all] at reindex
  simpa only [wt, sum_add_distrib] using reindex

end Overfull.V64.Marking
