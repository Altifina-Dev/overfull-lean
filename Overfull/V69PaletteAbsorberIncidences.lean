import Overfull.V69PaletteCirculation

/-! Counting the members, their arc occurrences and the prescribed charge
at an endpoint from the summed degree in Lemma 5.3. -/

namespace Overfull.V69.Palette.Absorber
open Circulation Finset
open scoped Classical

variable {V E : Type} (D : Extension V E)

noncomputable def freq (a : E ⊕ D.A) := (univ.filter (fun j => a ∈ D.listed j)).card

noncomputable def auxIn (j : D.I) : Finset D.A := univ.filter (fun a => Sum.inr a ∈ D.listed j)

noncomputable def incident [Fintype E] (x : V ⊕ D.W) := ∑ j, (univ.filter (fun a : E ⊕ D.A =>
  a ∈ D.listed j ∧ Frame.touches x (D.ends a))).card

variable [Fintype E] [Fintype V]

theorem freq_pos {t h} {β : ℕ} (H : D.Valid t h β) (a : E ⊕ D.A) : 0<freq D a := by
  obtain ⟨i,hi⟩ := H.occurs a
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

omit [Fintype V] [Fintype E] in
theorem freq_aux (a : D.A) : (univ.filter (fun i => a ∈ auxIn D i)).card = freq D (.inr a) := by
  simp [auxIn,freq]

omit [Fintype V] in
theorem degree_eq_freq (x : V ⊕ D.W) :
    incident D x = ∑ a ∈ univ.filter (fun a => Frame.touches x (D.ends a)), freq D a := by
  simp only [incident,card_filter,sum_filter,freq]
  rw [sum_comm]
  apply sum_congr rfl; intro a _
  by_cases hit : Frame.touches x (D.ends a) <;> simp [hit]

theorem total_frequency : (∑ a : E ⊕ D.A, freq D a) ≤ ∑ x, incident D x := by
  simp only [degree_eq_freq,sum_filter]
  rw [sum_comm]
  apply sum_le_sum; intro a _
  have hit : Frame.touches (D.ends a).1 (D.ends a) := Or.inl rfl
  calc _ = (if Frame.touches (D.ends a).1 (D.ends a) then freq D a else 0) := by simp [hit]
       _ ≤ _ := single_le_sum (f := fun x => if Frame.touches x (D.ends a) then freq D a else 0)
         (fun _ _ => Nat.zero_le _) (mem_univ _)

theorem member_count {t h} {β : ℕ} (H : D.Valid t h β) : Fintype.card D.I ≤ ∑ x, incident D x := by
  have nonempty (i : D.I) : ∃ a, a ∈ D.listed i := by
    rcases H.cycle i with ⟨p,_,_,_,f,eq,_⟩ | ⟨a,b,_,_,_,eq⟩
    · exact ⟨f 0,eq ▸ (Set.mem_range_self 0 : f 0 ∈ Set.range f)⟩
    · exact ⟨a,eq ▸ Or.inl rfl⟩
  apply le_trans _ (total_frequency D)
  simp only [freq,card_filter]
  rw [sum_comm]
  calc _ = ∑ _i : D.I,1 := by simp
       _ ≤ _ := sum_le_sum (fun i _ => by
         obtain ⟨a,ha⟩ := nonempty i
         have H := single_le_sum (f := fun a => if a ∈ D.listed i then 1 else 0)
           (fun a _ => Nat.zero_le _) (mem_univ a)
         simpa [ha] using H)

theorem aux_frequency : (∑ a : D.A, freq D (.inr a)) ≤ ∑ x, incident D x := by
  have H := total_frequency D
  rw [Fintype.sum_sum_type] at H
  exact (Nat.le_add_left _ _).trans H

omit [Fintype V] in
theorem aux_endpoint (x : V ⊕ D.W) : (∑ a ∈ univ.filter (fun a : D.A =>
    Frame.touches x (D.ends (.inr a))), freq D (.inr a)) ≤ incident D x := by
  rw [degree_eq_freq]
  simp only [sum_filter,Fintype.sum_sum_type]
  exact Nat.le_add_left _ _

end Overfull.V69.Palette.Absorber
