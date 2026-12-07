import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Dedup
import Mathlib.Tactic

/-! Backtracking for a hereditary finite family. A discarded extension has no admissible
superset. Each successful leaf is returned as one distinct row. -/

namespace Overfull.V69.BoundedOrder.Backtrack

variable {α : Type*} [DecidableEq α]

def rows (accept : Finset α → Bool) : List α → Finset α → List (Finset α)
  | [], M => [M]
  | p :: ps, M =>
    let unchanged := rows accept ps M
    if accept (insert p M) then unchanged ++ rows accept ps (insert p M) else unchanged

theorem mem_rows (accept : Finset α → Bool)
    (down : ∀ {A B}, A ⊆ B → accept B → accept A) (ps : List α) (M T : Finset α)
    (ok : accept M) :
    T ∈ rows accept ps M ↔ M ⊆ T ∧ T ⊆ M ∪ ps.toFinset ∧ accept T := by
  induction ps generalizing M with
  | nil =>
    simp only [rows,List.mem_singleton,List.toFinset_nil,Finset.union_empty]
    constructor
    · rintro rfl
      exact ⟨Finset.Subset.rfl,Finset.Subset.rfl,ok⟩
    · exact fun h => Finset.Subset.antisymm h.2.1 h.1
  | cons p ps ih =>
    have ins : M ∪ (p::ps).toFinset = insert p (M ∪ ps.toFinset) := by ext; simp
    have swap : insert p M ∪ ps.toFinset = insert p (M ∪ ps.toFinset) := by ext; simp
    rw [ins]
    constructor
    · intro member
      simp only [rows] at member
      split at member
      next good =>
        rcases List.mem_append.mp member with l|r
        · obtain ⟨a,b,c⟩ := (ih _ ok).mp l
          exact ⟨a,b.trans (Finset.subset_insert ..),c⟩
        · obtain ⟨a,b,c⟩ := (ih _ good).mp r
          exact ⟨(Finset.subset_insert ..).trans a,swap ▸ b,c⟩
      next =>
        obtain ⟨a,b,c⟩ := (ih _ ok).mp member
        exact ⟨a,b.trans (Finset.subset_insert ..),c⟩
    · rintro ⟨sub,within,accepted⟩
      by_cases hp : p ∈ T
      · have included : insert p M ⊆ T := Finset.insert_subset hp sub
        have good := down included accepted
        simp only [rows,good,ite_true,List.mem_append]
        exact .inr ((ih _ good).mpr ⟨included,swap ▸ within,accepted⟩)
      · have kept : T ⊆ M ∪ ps.toFinset := by
          intro v hv
          rcases Finset.mem_insert.mp (within hv) with e|e
          · exact (hp (e ▸ hv)).elim
          · exact e
        have hit := (ih _ ok).mpr ⟨sub,kept,accepted⟩
        simp only [rows]
        split <;> simp [hit]

theorem nodup (accept : Finset α → Bool)
    (down : ∀ {A B}, A ⊆ B → accept B → accept A) (ps : List α) (M : Finset α) (ok : accept M)
    (unique : ps.Nodup) (fresh : ∀ p ∈ ps, p ∉ M) : (rows accept ps M).Nodup := by
  induction ps generalizing M with
  | nil => simp [rows]
  | cons p ps ih =>
    obtain ⟨outside,uq⟩ := List.nodup_cons.mp unique
    have no := fresh p List.mem_cons_self
    have tail (q) (hq : q ∈ ps) := fresh q (List.mem_cons_of_mem _ hq)
    have old := ih M ok uq tail
    simp only [rows]
    split
    next good =>
      apply List.nodup_append'.mpr
      refine ⟨old,ih _ good uq (fun q hq => ?_),?_⟩
      · simp only [Finset.mem_insert]
        exact not_or.mpr ⟨fun h => outside (h ▸ hq),tail q hq⟩
      · intro T left right
        have a := (mem_rows accept down _ _ _ ok).mp left
        have b := (mem_rows accept down _ _ _ good).mp right
        rcases Finset.mem_union.mp (a.2.1 (b.1 (Finset.mem_insert_self ..))) with inside|inTail
        · exact no inside
        · exact outside (List.mem_toFinset.mp inTail)
    next => exact old

theorem length_le (accept : Finset α → Bool) (ps : List α) (M : Finset α) :
    (rows accept ps M).length ≤ 2^ps.length := by
  induction ps generalizing M with
  | nil => simp [rows]
  | cons p ps ih =>
    simp only [rows,List.length_cons,pow_succ]
    split
    · rw [List.length_append]
      have a := ih M
      have b := ih (insert p M)
      omega
    · exact (ih M).trans (by omega)

/-- Number of visited search nodes, with one terminal node per returned row. -/
def visits (accept : Finset α → Bool) : List α → Finset α → ℕ
  | [], _ => 1
  | p :: ps, M => 1 + visits accept ps M +
      if accept (insert p M) then visits accept ps (insert p M) else 0

theorem visit_bound (accept : Finset α → Bool) (ps : List α) (M : Finset α) :
    0 < (rows accept ps M).length ∧
    visits accept ps M ≤ (ps.length+1)*(rows accept ps M).length := by
  induction ps generalizing M with
  | nil => simp [rows,visits]
  | cons p ps ih =>
    have a := ih M
    have b := ih (insert p M)
    by_cases ok : accept (insert p M) = true
    · simp only [rows,visits,ok,ite_true,List.length_append,List.length_cons]
      constructor
      · omega
      · rw [Nat.add_mul,one_mul,Nat.mul_add]
        omega
    · simp only [rows,visits,ite_eq_right ok,List.length_cons,Nat.add_zero]
      exact ⟨a.1,by rw [Nat.add_mul,one_mul]; omega⟩

end Overfull.V69.BoundedOrder.Backtrack
