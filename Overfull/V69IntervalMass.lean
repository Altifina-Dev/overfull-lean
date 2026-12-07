import Overfull.V69IntervalAllocate
import Overfull.V69CoverMatrix
import Overfull.V69MatchingExtraction

/-! Query a contiguous palette segment using binary run lengths. The
matching incidence model and the scalar run counts agree, including the
empty matching and its contribution to the color total. -/

namespace Overfull.V69.Intervals

open Finset Overfull.V69.Extraction Overfull.V69.Cover

variable {α : Type*}

theorem mass_spec (f : α → ℕ) (L : Runs α) : mass f L = ((expand L).map f).sum := by
  induction L with
  | nil => rfl
  | cons h t ih =>
    rcases h with ⟨x,k⟩
    simp [mass,expand,ih]

def windowMass (lo len : ℕ) (f : α → ℕ) (L : Runs α) :=
  mass f (splitAt len (splitAt lo L).2).1

theorem windowMass_spec (lo len : ℕ) (f : α → ℕ) (L : Runs α) :
    windowMass lo len f L = ((((expand L).drop lo).take len).map f).sum := by
  rw [windowMass,mass_spec,(split_lists _ _).1,(split_lists _ _).2]

theorem mass_one (L : Runs α) : mass (fun _ => 1) L = width L := by
  induction L with
  | nil => rfl
  | cons h t ih => rcases h with ⟨x,k⟩; simp [mass,width,ih]

theorem incidence {n : ℕ} (p : Option (Pair n)) (L : Runs (Row n)) :
    usage column (counts L) p = mass (fun M => if p ∈ column M then 1 else 0) L := by
  induction L with
  | nil => simp [counts,usage,mass]
  | cons h t ih =>
    obtain ⟨M,k⟩ := h
    rw [counts,usage_restore,ih,mass]
    split <;> simp_all [Nat.add_comm]

theorem positive_row {n : ℕ} (L : Runs (Row n)) (M : Row n) (pos : 0 < counts L M) :
    ∃ k, (M,k) ∈ L ∧ 0 < k := by
  induction L with
  | nil => simp [counts] at pos
  | cons h t ih =>
    obtain ⟨A,k⟩ := h
    by_cases active : A = M ∧ 0 < k
    · exact ⟨k,List.mem_cons.mpr (.inl (Prod.ext active.1.symm rfl)),active.2⟩
    · have old : 0 < counts t M := by
        simp only [counts,restore] at pos
        split at pos <;> grind
      obtain ⟨j,hj,hpos⟩ := ih old
      exact ⟨j,List.mem_cons_of_mem _ hj,hpos⟩

theorem model_of_runs {n D : ℕ} {μ : Pair n → ℕ} (L : Runs (Row n)) (total : width L = D)
    (pairs : ∀ p, mass (fun M => if p ∈ M then 1 else 0) L = μ p)
    (valid : ∀ M k, (M,k) ∈ L → 0 < k → matching M) : Model column matching (data μ D) (counts L) := by
  constructor
  · intro p
    rw [incidence]
    cases p with
    | none => simpa [none_column,mass_one,data] using total
    | some p => simpa [some_column,data] using pairs p
  · intro M pos
    obtain ⟨k,inL,hk⟩ := positive_row L M pos
    exact valid M k inL hk

end Overfull.V69.Intervals
