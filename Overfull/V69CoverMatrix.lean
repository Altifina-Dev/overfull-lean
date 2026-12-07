import Overfull.V69ExtractionCounts
import Overfull.V69MatchingCounts

/-! The matching incidence matrix for repeated extraction, with a row for
the color total and a row for each pair of vertices. Columns of zero
multiplicity may be omitted from a physical matching certificate. -/

namespace Overfull.V69.Cover

open Finset Overfull.V64 Extraction

abbrev Pair (n : ℕ) := Sym2 (Fin n)
abbrev Row (n : ℕ) := Finset (Pair n)

def column {n : ℕ} (M : Row n) : Finset (Option (Pair n)) := insert none (M.image some)
def data {n : ℕ} (μ : Pair n → ℕ) (D : ℕ) : Option (Pair n) → ℕ := fun o => o.elim D μ

def matching {n : ℕ} (M : Row n) : Prop :=
  ∀ p ∈ M, ∀ q ∈ M, ∀ v : Fin n, v ∈ p → v ∈ q → p = q

theorem none_column {n : ℕ} (M : Row n) : none ∈ column M := mem_insert_self ..

theorem some_column {n : ℕ} (M : Row n) (p : Pair n) : some p ∈ column M ↔ p ∈ M := by
  simp [column]

variable {n : ℕ} {E : Type*} [Fintype E] (G : Multigraph (Fin n) E)
variable (μ : Pair n → ℕ) (weights : ∀ p, μ p = (G.bundle p).card)

open scoped Classical

private theorem sum_supported (f : Row n → ℕ) (zero : ∀ M, ¬G.SupportMatching M → f M = 0) :
    (∑ A : G.Pattern, f A.val) = ∑ M, f M := by
  let T := univ.filter G.SupportMatching
  rw [←sum_subtype T (by simp [T]) f]
  exact sum_subset (subset_univ T) (fun M _ absent => zero M (by simpa [T] using absent))

include weights in
theorem live_of_model {D : ℕ} {x : Row n → ℕ} (hx : Model column matching (data μ D) x)
    {M : Row n} (pos : 0 < x M) : G.SupportMatching M := by
  refine ⟨fun p hp => card_pos.mp ?_,hx.2 M pos⟩
  rw [←weights]
  exact pos.trans_le (coefficient_le column matching hx ((some_column M p).mpr hp))

include weights in
theorem model_iff_color (D : ℕ) :
    (∃ x, Model column matching (data μ D) x) ↔ G.Colorable D := by
  rw [G.colorable_iff_matchingCounts]
  constructor
  · rintro ⟨x,hx⟩
    have zero (A) (absent : ¬G.SupportMatching A) : x A = 0 :=
      Nat.eq_zero_of_not_pos (fun h => absent (live_of_model G μ weights hx h))
    refine ⟨fun M => x M.val,?_,fun p => ?_⟩
    · have h := hx.1 none
      simp only [usage,none_column,ite_true,data,Option.elim_none] at h
      exact (sum_supported G x zero).trans h
    · have h := hx.1 (some p)
      simp only [usage,some_column,data,Option.elim_some,weights] at h
      have total := sum_supported G (fun M => if p ∈ M then x M else 0)
        (fun M absent => by simp [zero M absent])
      convert! total.trans h using 1
      congr! 10
  · rintro ⟨m,hm⟩
    let x (A : Row n) := if h : G.SupportMatching A then m ⟨A,h⟩ else 0
    have zero (A) (no : ¬G.SupportMatching A) : x A = 0 := by simp [x,no]
    have same (A : G.Pattern) : x A.val = m A := by simp [x,A.property]
    refine ⟨x,fun p => ?_,fun A h => ?_⟩
    · cases p with
      | none =>
        simp only [usage,none_column,ite_true,data,Option.elim_none,←sum_supported G x zero]
        simpa only [same] using hm.1
      | some p =>
        have total := sum_supported G (fun A => if p ∈ A then x A else 0)
          (fun A no => by simp [zero A no])
        simp only [usage,some_column,data,Option.elim_some,weights,←total,same]
        convert! hm.2 p using 1
        congr! 10
    · by_cases ok : G.SupportMatching A
      · exact fun p hp q hq => ok.2 hp hq
      · exact (Nat.not_lt_zero _ (zero A ok ▸ h)).elim

end Overfull.V69.Cover
