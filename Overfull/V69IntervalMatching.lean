import Overfull.V69IntervalMass

/-! Insert a single support pair into a palette. Counts are changed only
for that pair, matching incidence is preserved, and a greedy insertion
adds at most one interval breakpoint. -/

namespace Overfull.V69.Intervals

open Finset Overfull.V69.Cover

variable {n : ℕ}

def free (p : Pair n) (M : Row n) : Bool :=
  decide (∀ q ∈ M, ∀ v ∈ p.toFinset, v ∉ q)

theorem free_iff (p : Pair n) (M : Row n) : free p M = true ↔ ∀ q ∈ M, ∀ v, v ∈ p → v ∉ q := by
  simp [free,Sym2.mem_toFinset]

theorem absent_when_free {p : Pair n} {M : Row n} (ok : free p M = true) : p ∉ M := by
  intro hp
  obtain ⟨v,hv⟩ : ∃ v, v ∈ p := by
    induction p using Sym2.inductionOn with
    | _ u v => exact ⟨u,by simp⟩
  exact (free_iff p M).mp ok p hp v hv hv

theorem insert_matching {p : Pair n} {M : Row n} (ok : free p M = true) (m : matching M) :
    matching (insert p M) := by
  intro a ha b hb v va vb
  rcases mem_insert.mp ha with rfl|a
  · rcases mem_insert.mp hb with rfl|b
    · rfl
    · exact ((free_iff _ _).mp ok _ b v va vb).elim
  · rcases mem_insert.mp hb with rfl|b
    · exact ((free_iff _ _).mp ok _ a v vb va).elim
    · exact m _ a _ b v va vb

def tryInsert (p : Pair n) (M : Row n) : Row n := if free p M then insert p M else M

theorem try_match (p : Pair n) (M : Row n) (m : matching M) : matching (tryInsert p M) := by
  unfold tryInsert
  split
  · exact insert_matching (by assumption) m
  · exact m

def fit (p : Pair n) (k : ℕ) (L : Runs (Row n)) := allocate (free p) (insert p) k L

def copies (p : Pair n) (L : Runs (Row n)) := mass (fun M => if p ∈ M then 1 else 0) L

theorem fit_spec (p : Pair n) (k : ℕ) (L : Runs (Row n)) :
    width (fit p k L) = width L ∧ (fit p k L).length ≤ L.length+1 ∧
    (∀ q, copies q (fit p k L) = copies q L + if q=p then min k (supply (free p) L) else 0) ∧
    ((∀ r ∈ L, matching r.1) → ∀ r ∈ fit p k L, matching r.1) := by
  refine ⟨?_,allocation_length ..,?_,fun h => allocation_rows _ _ matching (fun _ ok m => insert_matching ok m) L h k⟩
  · have eq := allocation_mass (free p) (insert p) (fun _ => 1) 0 (by simp) L k
    simpa [fit,mass_one] using eq
  · intro q
    have eq := allocation_mass (free p) (insert p) (fun M => if q ∈ M then 1 else 0)
      (if q=p then 1 else 0) (by
        intro M ok
        by_cases same : q=p
        · subst q; simp [absent_when_free ok]
        · simp [same]) L k
    by_cases same : q=p <;> simpa [fit,copies,same] using eq

def touches (u : Fin n) (M : Row n) : Bool := decide (∃ p ∈ M, u ∈ p)

def windowLoad (u : Fin n) (lo len : ℕ) (L : Runs (Row n)) :=
  windowMass lo len (fun M => if touches u M then 1 else 0) L

theorem windowLoad_spec (u : Fin n) (lo len : ℕ) (L : Runs (Row n)) :
    windowLoad u lo len L = ((((expand L).drop lo).take len).map
      (fun M => if touches u M then 1 else 0)).sum :=
  windowMass_spec ..

end Overfull.V69.Intervals
