import Overfull.V64OutsideRows
import Overfull.V64PetersenMatchingPartition

/-! Lemma 11.1. The matching coefficients bound the retained copies on
the three pairs incident with the specified vertex. -/

namespace Overfull.V64.OutsideAttachments

open Finset PetersenWeights
open scoped Classical

variable {E : Type*} [Fintype E] {R : Multigraph PetersenVertex E}

theorem coefficients_of_nonfactorizable {D : ℕ} (support :
    ∀ u v, 0 < R.multiplicity u v ↔ PetersenAdjacent u v)
    (reg : R.Regular D) (odd : R.NoOverfull D) (bad : ¬ R.OneFactorization D) :
    ∃ c : Row → ℕ, D = 3 + ∑ j, c j ∧ ∀ p : Slot,
      R.multiplicity (ends p).1 (ends p).2 = 1 + c (rows p).1 + c (rows p).2 := by
  let l := layoutOfSupport support
  obtain ⟨base,c,limit,sum,weights⟩ := l.coefficient_data reg odd
  have one : base = 1 := by
    by_contra! h
    have zero : base = 0 := by omega
    apply bad
    exact factor_of_matching_weights (l := l) (c := c) reg (by simpa [zero] using sum)
      (fun p => by simpa [zero] using weights p)
  exact ⟨c,by simpa [one] using sum,fun p => (l.weight_eq_multiplicity p).symm.trans (one ▸ weights p)⟩

theorem blocked_coefficient {S : Finset PetersenVertex} {w : Slot → ℕ} {c : Row → ℕ} {r : ℕ}
    (values : ∀ p, w p = 1 + c (rows p).1 + c (rows p).2) (cap : ∀ p, inside S p → w p ≤ r)
    {j : Row} (hj : blocked S j) : c j + 1 ≤ r := by
  obtain ⟨p,hp,hS⟩ := hj
  have bound := cap p hS
  rw [values] at bound
  rcases row_mem.mp hp with eq | eq <;> rw [eq] <;> omega

theorem exists_unblocked_row {S : Finset PetersenVertex} {w : Slot → ℕ} {c : Row → ℕ} {r D : ℕ}
    (hr : 0 < r) (large : 6*r-3 < D) (total : D = 3+∑ j, c j)
    (values : ∀ p, w p = 1 + c (rows p).1 + c (rows p).2) (cap : ∀ p, inside S p → w p ≤ r) :
    ∃ j, ¬ blocked S j := by
  by_contra! all
  have each (j : Row) : c j ≤ r-1 := by have := blocked_coefficient values cap (all j); omega
  have sum := sum_le_sum (s := (univ : Finset Row)) (fun j _ => each j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  omega

private theorem pair_first (c : Row → ℕ) (p : Slot) (b : Bool) :
    c (rows p).1 + c (rows p).2 = c (first p b) + c (first p (!b)) := by
  cases b <;> simp [first,Nat.add_comm]

/-- This numerical version accepts retained counts directly. Applied to
edges entering an induced obstruction, it avoids making an arbitrary
choice of an injection between two sets of parallel labels. -/
theorem attachment_weights {S : Finset PetersenVertex} {z : PetersenVertex} {D r s : ℕ}
    (hr : 0 < r) (large : 6*r < D) (rs : r ≤ s) (five : S.card = 5) (outside : z ∉ S)
    {w f : Slot → ℕ} {c : Row → ℕ} (total : D = 3+∑ j, c j)
    (values : ∀ p, w p = 1 + c (rows p).1 + c (rows p).2) (cap : ∀ p, inside S p → w p ≤ r)
    (kept : ∀ p, f p ≤ w p) (truncated : ∀ i, meets S (around z i) → f (around z i) ≤ s) :
    ∑ p ∈ vertexSlots z, f p ≤ 2*s+2*r-1 := by
  obtain ⟨i,h⟩ := matching_cases S five (exists_unblocked_row hr (by omega) total values cap) z outside
  let a := around z i
  let b := around z (i+1)
  let d := around z (i+2)
  obtain ⟨ab,ad,bd⟩ := around_distinct z i
  have sum : ∑ p ∈ vertexSlots z, f p = f a + (f b + f d) := by
    rw [← around_slots z i]
    simp [a,b,d,ab,ad,bd]
  rw [sum]
  rcases h with ⟨ha,hb,h₁,h₂⟩ | ⟨ha,x,y,hp,hb,hd⟩
  · have cutA : f a ≤ s := truncated _ ha
    have cutB : f b ≤ s := truncated _ hb
    have b₁ : c (rows d).1 + 1 ≤ r := blocked_coefficient values cap h₁
    have b₂ : c (rows d).2 + 1 ≤ r := blocked_coefficient values cap h₂
    have upper := (kept d).trans (values d).le
    omega
  · have cutA : f a ≤ s := truncated _ ha
    have b₁ : c (first b (!x)) + 1 ≤ r := blocked_coefficient values cap hb
    have b₂ : c (first d (!y)) + 1 ≤ r := blocked_coefficient values cap hd
    obtain ⟨p,hj,hk,hS⟩ := hp
    have ne : first b x ≠ first d y := around_rows_distinct z i x y
    have bound := cap p hS
    rw [values] at bound
    have joint : c (first b x) + c (first d y) + 1 ≤ r := by
      rcases (show first b x = (rows p).1 ∨ first b x = (rows p).2 from row_mem.mp hj) with u | u <;>
        rcases (show first d y = (rows p).1 ∨ first d y = (rows p).2 from row_mem.mp hk) with v | v <;>
        rw [u,v] at ne ⊢ <;> first | exact (ne rfl).elim | omega
    have limit (p : Slot) (k : Bool) : f p ≤ 1 + (c (first p k) + c (first p (!k))) := by
      rw [← pair_first]
      exact (kept p).trans ((values p).trans (Nat.add_assoc ..)).le
    have limB := limit b x
    have limD := limit d y
    omega

theorem outside_attachments {D r s : ℕ} (hr : 0 < r) (large : 6*r < D) (rs : r ≤ s)
    (support : ∀ u v, 0 < R.multiplicity u v ↔ PetersenAdjacent u v)
    (reg : R.Regular D) (feasible : R.Feasible D) (bad : ¬ R.OneFactorization D)
    (S : Finset PetersenVertex) (five : S.card = 5) (z : PetersenVertex) (outside : z ∉ S)
    (cap : ∀ u ∈ S, ∀ v ∈ S, R.multiplicity u v ≤ r)
    (F : Finset E) (retained : F ⊆ R.incidentEdges z)
    (localCap : ∀ u ∈ S, (F ∩ R.parallelEdges z u).card ≤ s) :
    F.card ≤ min D (2*s+2*r-1) := by
  classical
  apply le_min ((card_le_card retained).trans (reg z).le)
  obtain ⟨c,total,values⟩ := coefficients_of_nonfactorizable support reg feasible.2 bad
  let l := layoutOfSupport support
  let f (p : Slot) := (F.filter (fun e => l.slot e = p)).card
  have count : F.card = ∑ p ∈ vertexSlots z, f p :=
    card_eq_sum_card_fiberwise (fun e he => (l.incident_iff e z).mp (R.mem_incidentEdges.mp (retained he)))
  rw [count]
  apply attachment_weights hr large rs five outside total values (fun p h => cap _ h.1 _ h.2)
  · intro p
    rw [← l.weight_eq_multiplicity]
    exact card_le_card (fun e he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩)
  · intro i hit
    let p := around z i
    have slots : ∀ u, Presents p z u → F.filter (fun e => l.slot e = p) = F ∩ R.parallelEdges z u := by
      intro u pair
      ext e
      simp only [mem_filter,mem_inter,Multigraph.parallelEdges,mem_univ,true_and,l.slot_iff]
      rcases pair with same | same
      · rw [same]
      · simp [same,Multigraph.Joins,or_comm]
    have exhaust : (ends p).1 = z ∨ (ends p).2 = z := around_ends z i
    change (ends p).1 ∈ S ∨ (ends p).2 ∈ S at hit
    rcases exhaust with eq | eq
    · have h := hit.resolve_left (fun h => outside (eq ▸ h))
      exact (congrArg card (slots _ (Or.inl (Prod.ext eq rfl)))).le.trans (localCap _ h)
    · have h := hit.resolve_right (fun h => outside (eq ▸ h))
      exact (congrArg card (slots _ (Or.inr (Prod.ext rfl eq)))).le.trans (localCap _ h)

end Overfull.V64.OutsideAttachments
