import Overfull.BoundaryFiveShore

/-! The maximization over short crossing records in §4.2, Step 2. -/

namespace Overfull.BoundaryRecords

open Finset
open scoped Classical

variable {C E X L : Type*} [DecidableEq C] [DecidableEq E]

omit [DecidableEq E] in
/-- At least half of the colours have unmarked records of bounded size. -/
theorem many_short [Fintype C] (record : C → Finset E) (marked : Finset C)
    (few : marked.card ≤ 2) (large : 8≤Fintype.card C)
    (budget : ∑ c, (record c).card ≤ 120000*Fintype.card C) :
    let short := (univ.filter fun c => (record c).card≤500000) \ marked
    Fintype.card C ≤ 2*short.card := by
  let qualifies (c : C) := (record c).card≤500000
  let long := univ.filter (fun c => ¬qualifies c)
  have cost : 500000*long.card ≤ ∑ c ∈ long, (record c).card := by
    have h := sum_le_sum (s := long) (fun c hc => (by
      have above := (mem_filter.mp hc).2
      change ¬ (record c).card≤500000 at above
      omega : 500000 ≤ (record c).card))
    simpa [mul_comm] using h
  have sub := sum_le_sum_of_subset_of_nonneg (subset_univ long) (fun _ _ _ => Nat.zero_le _)
    (f := fun c => (record c).card)
  have split := card_filter_add_card_filter_not (s := (univ : Finset C)) qualifies
  have del := card_le_card (inter_subset_right (s₁ := univ.filter qualifies) (s₂ := marked))
  have pieces := card_sdiff_add_card_inter (univ.filter qualifies) marked
  change Fintype.card C ≤ 2*((univ.filter qualifies) \ marked).card
  change (univ.filter qualifies).card+long.card=univ.card at split
  rw [card_univ] at split
  omega

/-- The selected family has positive density and every additional single
record entry appears in at most one eight-hundredth of its colours. -/
theorem select_records (short : Finset C) (nonempty : short.Nonempty) (record : C → Finset E)
    (M : ℕ) (bounded : ∀ c ∈ short, (record c).card ≤ M) :
    ∃ (A : Finset E) (R : Finset C), R=short.filter (fun c => A ⊆ record c) ∧
      R.Nonempty ∧ A.card≤M ∧ short.card ≤ R.card*800^M ∧
      ∀ e ∉ A, 800*(R.filter fun c => e ∈ record c).card ≤ R.card := by
  classical
  let count (A : Finset E) := (short.filter fun c => A ⊆ record c).card
  let pool := short.biUnion (fun c => (record c).powerset)
  have zero : ∅∈pool := by
    obtain ⟨c,hc⟩ := nonempty
    exact mem_biUnion.mpr ⟨c,hc,mem_powerset.mpr (empty_subset _)⟩
  let score (A : Finset E) := count A * 800^A.card
  obtain ⟨A,inPool,maximal⟩ := exists_max_image pool score ⟨_,zero⟩
  let R := short.filter (fun c => A ⊆ record c)
  obtain ⟨first,hfirst,sub⟩ := mem_biUnion.mp inPool
  have contained := mem_powerset.mp sub
  have size := (card_le_card contained).trans (bounded first hfirst)
  have compare := maximal ∅ zero
  have base : short.card ≤ R.card*800^A.card := by simpa [score,count,R] using compare
  refine ⟨A,R,rfl,⟨first,mem_filter.mpr ⟨hfirst,contained⟩⟩,size,
    base.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) size)),?_⟩
  intro e absent
  let extra := R.filter (fun c => e ∈ record c)
  have eq : extra = short.filter (fun c => insert e A ⊆ record c) := by
    ext c
    simp only [extra,R,mem_filter,insert_subset_iff]
    tauto
  by_cases empty : extra=∅
  · change 800*extra.card ≤ R.card
    simp [empty]
  · obtain ⟨c,hc⟩ := nonempty_iff_ne_empty.mpr empty
    rw [eq] at hc
    have mem : insert e A ∈ pool := mem_biUnion.mpr ⟨c,(mem_filter.mp hc).1,mem_powerset.mpr (mem_filter.mp hc).2⟩
    have best := maximal _ mem
    change count (insert e A)*800^(insert e A).card ≤ R.card*800^A.card at best
    rw [card_insert_of_notMem absent,pow_succ] at best
    have bound : (800*extra.card)*800^A.card ≤ R.card*800^A.card := by
      have counts : extra.card=count (insert e A) := congrArg card eq
      simpa [counts,mul_assoc,mul_left_comm,mul_comm] using best
    exact Nat.le_of_mul_le_mul_right bound (by positivity)

end Overfull.BoundaryRecords
