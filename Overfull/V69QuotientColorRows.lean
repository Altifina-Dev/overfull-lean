import Overfull.V69QuotientColorWindows
import Overfull.V69IntervalCapacity

/-! Transfer validity and pair counts between runs, palette indices,
and the two parts of the initial palette. -/

namespace Overfull.V69.QuotientColor

open Finset Cover Intervals Extraction

variable {α : Type*}

theorem mass_append (f : α → ℕ) (L R : Runs α) : mass f (L++R) = mass f L+mass f R := by
  simp [mass_spec]

theorem width_append (L R : Runs α) : width (L++R) = width L+width R := by
  simp only [←length_expand,expand_append,List.length_append]

theorem mass_split (f : α → ℕ) (L : Runs α) (cut : ℕ) :
    mass f (splitAt cut L).1 + mass f (splitAt cut L).2 = mass f L := by
  rw [←mass_append]
  simp only [mass_spec,expand_append,(split_spec L cut).1]

theorem rows_of_model {n D : ℕ} (L : Runs (Row n)) (μ : Pair n → ℕ)
    (ok : Model column matching (data μ D) (counts L)) (pos : ∀ w ∈ L, 0 < w.2) : ∀ w ∈ L, matching w.1 := by
  intro w hw
  obtain ⟨M,k⟩ := w
  apply ok.2
  have bound : k ≤ counts L M := by
    clear ok pos
    induction L with
    | nil => simp at hw
    | cons h t ih =>
      obtain ⟨q,j⟩ := h
      rw [counts,restore]
      rcases List.mem_cons.mp hw with eq|tail
      · cases eq; simp
      · apply (ih tail).trans
        omega
  exact (pos _ hw).trans_le bound

theorem mem_expand_iff (L : Runs α) (x : α) :
    x ∈ expand L ↔ ∃ k, (x,k) ∈ L ∧ 0 < k := by
  induction L with
  | nil => simp [expand]
  | cons h t ih =>
    obtain ⟨u,j⟩ := h
    simp only [expand,List.mem_append,List.mem_replicate,ih,List.mem_cons,Prod.mk.injEq]
    constructor
    · rintro (⟨hj,rfl⟩|⟨k,hk,h⟩)
      · exact ⟨j,Or.inl ⟨rfl,rfl⟩,Nat.pos_of_ne_zero hj⟩
      · exact ⟨k,Or.inr hk,h⟩
    · rintro ⟨k,h,hk⟩
      rcases h with ⟨rfl,rfl⟩|h
      · exact Or.inl ⟨hk.ne',rfl⟩
      · exact Or.inr ⟨k,h,hk⟩

theorem matches_at {n : ℕ} (L : Runs (Row n)) (ok : ∀ w ∈ L, matching w.1) {i : ℕ} (hi : i < width L) :
    matching (atColor L i) := by
  have bound : i < (expand L).length := by simpa using hi
  rw [atColor,List.getElem?_eq_getElem bound,Option.getD_some]
  obtain ⟨k,member,_⟩ := (mem_expand_iff L _).mp (List.getElem_mem (l := expand L) bound)
  exact ok (_,k) member

theorem rows_of_index {n : ℕ} (L : Runs (Row n)) (ok : ∀ i < width L, matching (atColor L i)) :
    ∀ M k, (M,k) ∈ L → 0 < k → matching M := by
  intro M k hw hk
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp ((mem_expand_iff L M).mpr ⟨k,hw,hk⟩)
  have w := ok i (by simpa using hi)
  simpa [atColor,List.getElem?_eq_getElem hi,e] using w

theorem positive_mass {n : ℕ} (L : Runs (Row n)) (f : Row n → ℕ) : mass f (positiveRows L) = mass f L := by
  induction L with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨x,k⟩ := h
    by_cases zero : k=0
    · subst k; simpa [positiveRows,mass] using ih
    · have h := Nat.pos_of_ne_zero zero
      change mass f (List.filter _ ((x,k)::t)) = _
      simp [h,mass,← ih,positiveRows]

end Overfull.V69.QuotientColor
