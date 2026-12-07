import Overfull.V64CriticalMatchingSupport
import Mathlib.Logic.Equiv.Sum

/-! Match the boundary edges of a replacement while preserving the coloring
of its parts. Only the two pentagon edges at the old vertex may have a
neighbor color different from that of the heavy spoke. -/

namespace Overfull.V64.ForbiddenExamples

open Finset
open scoped Classical

variable {A B : Type*} [Fintype A] [Fintype B] {p : ℕ}

private theorem extend_partial (n : Fintype.card A = Fintype.card B)
    (S : Finset A) (f : S ↪ B) : ∃ σ : A ≃ B, ∀ x : S, σ x.val = f x := by
  let T := Set.range f
  let left : S ≃ T := Equiv.ofInjective f f.injective
  let right : {x : A // x ∉ S} ≃ {y : B // y ∉ T} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,n,Fintype.card_congr left])
  let σ := (Equiv.sumCompl (fun x : A => x ∈ S)).symm.trans
    ((left.sumCongr right).trans (Equiv.sumCompl (fun y : B => y ∈ T)))
  exact ⟨σ,fun x => by simp [σ,Equiv.sumCompl_symm_apply_of_pos x.property,left]; rfl⟩

theorem colored_pairing (size : Fintype.card A = Fintype.card B) (large : 4 ≤ p)
    (a : A → Fin p) (b : B → Fin p) (w : Fin p)
    (few : (univ.filter fun x => a x ≠ w).card ≤ 2) (avoid : ∀ y, b y ≠ w)
    (rich : ∀ j ≠ w, 2 ≤ (univ.filter fun y => b y = j).card) :
    ∃ σ : A ≃ B, ∀ x, a x ≠ b (σ x) := by
  let S := univ.filter (fun x => a x ≠ w)
  let unavailable := insert w (S.image a)
  have short : unavailable.card < p := by
    have := card_insert_le w (S.image a)
    have := card_image_le (s := S) (f := a)
    change S.card ≤ 2 at few
    change (insert w (S.image a)).card < p
    omega
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
    (show unavailable.card < (univ : Finset (Fin p)).card by simpa using short)
  have jw : j ≠ w := fun eq => hj (eq ▸ mem_insert_self ..)
  let T := univ.filter (fun y => b y = j)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card S ≤ Fintype.card T by
    simp only [Fintype.card_coe]
    exact few.trans (rich j jw))
  let g : S ↪ B := f.trans (Function.Embedding.subtype _)
  obtain ⟨σ,extend⟩ := extend_partial size S g
  refine ⟨σ,?_⟩
  intro x
  by_cases hx : x ∈ S
  · have eq : σ x = (f ⟨x,hx⟩).val := extend ⟨x,hx⟩
    rw [eq,(mem_filter.mp (f ⟨x,hx⟩).property).2]
    exact fun h => hj (mem_insert_of_mem (mem_image.mpr ⟨x,hx,h⟩))
  · have eq : a x = w := by by_contra ne; exact hx (mem_filter.mpr ⟨mem_univ _,ne⟩)
    rw [eq]
    exact (avoid _).symm

end Overfull.V64.ForbiddenExamples
