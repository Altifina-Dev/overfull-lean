import Overfull.V64BoundaryCompletionTightSets
import Overfull.V64BoundaryCompletionQuotientSlack

/-! The full augmented quotient `Q` is Eulerian (TeX lines 2470–2474):
"Before auxiliary edges are added, the degree at quotient label `j` has
parity `Δ p_j`, by summing the degrees in `G` over the original vertices
assigned to that label. The auxiliary edges add `Δ p_j` incidences there.
Consequently `Q` is Eulerian". -/

namespace Overfull.V64

open Finset ContractCircuit Forbidden
open scoped Classical

variable {V E W F L Ty : Type*} [Fintype V] [Fintype E] [Fintype F] [Fintype L] [Fintype Ty]

/-- The full augmented quotient is Eulerian. The data are those of
`tight_alternative`. -/
theorem augmentedQuotient_evenCuts (G : Multigraph V E) {D : ℕ} (reg : G.Regular D)
    (assign : V → L) (K : Multigraph W F) (ρ : W → V) (lab : W → L)
    (labEq : ∀ w, lab w = assign (ρ w)) (edge : F → E) (edgeInj : Function.Injective edge)
    (joins : ∀ f, G.Joins (ρ (K.ends f).1) (ρ (K.ends f).2) (edge f))
    (crossing : ∀ f, lab (K.ends f).1 ≠ lab (K.ends f).2)
    (allCrossing : ∀ e, assign (G.ends e).1 ≠ assign (G.ends e).2 → ∃ f, edge f = e)
    (pair : Ty → L × L)
    (auxInj : Function.Injective fun a : Ty × Bool => augmentLabel lab pair (.inr a))
    (auxOdd : ∀ j, (∃ a : Ty × Bool, augmentLabel lab pair (.inr a) = j) ↔
      Odd (univ.filter fun v => assign v = j).card) :
    EvenCuts (K.augmentedQuotient lab pair D) univ.val := by
  have loopQ : ∀ e : F ⊕ Ty × Fin D, ((K.augmentedQuotient lab pair D).left e).1 ≠
      ((K.augmentedQuotient lab pair D).right e).1 := by
    rintro (f | ⟨t,n⟩)
    · exact crossing f
    · intro h
      have eq : ((t,false) : Ty × Bool) = (t,true) := auxInj h
      exact Bool.false_ne_true (congrArg Prod.snd eq)
  rw [even_cuts_iff_singletons]
  intro j
  rw [slack_eq_cut]
  have none : (univ.filter fun e : F ⊕ Ty × Fin D =>
      Crossing (K.augmentedQuotient lab pair D) (atLabel j) e ∧
        (fun _ : F ⊕ Ty × Fin D => false) e = true) = ∅ := by
    rw [filter_eq_empty_iff]
    intro e _ h
    exact Bool.false_ne_true h.2
  have cut : univ.filter (Crossing (K.augmentedQuotient lab pair D) (atLabel j)) =
      univ.filter (Meets (K.augmentedQuotient lab pair D) j) := by
    ext e
    simp only [mem_filter,mem_univ,true_and]
    have hl : atLabel j ((K.augmentedQuotient lab pair D).left e).1 = true ↔
        ((K.augmentedQuotient lab pair D).left e).1 = j := by simp [atLabel]
    have hr : atLabel j ((K.augmentedQuotient lab pair D).right e).1 = true ↔
        ((K.augmentedQuotient lab pair D).right e).1 = j := by simp [atLabel]
    constructor
    · intro c
      by_cases l : ((K.augmentedQuotient lab pair D).left e).1 = j
      · exact Or.inl l
      · right
        by_contra r
        refine c ?_
        rw [Bool.eq_false_iff.mpr fun x => l (hl.mp x),
          Bool.eq_false_iff.mpr fun x => r (hr.mp x)]
    · rintro (l | r) c
      · have other : atLabel j ((K.augmentedQuotient lab pair D).right e).1 = true := by
          rw [← c]
          exact hl.mpr l
        exact loopQ e (l.trans (hr.mp other).symm)
      · have other : atLabel j ((K.augmentedQuotient lab pair D).left e).1 = true := by
          rw [c]
          exact hr.mpr r
        exact loopQ e ((hl.mp other).trans r.symm)
  have cutCard := crossing_card G assign K lab ρ edge labEq edgeInj joins crossing allCrossing j
    (univ.filter fun v => assign v = j) (fun v => by simp)
    (univ.filter fun f : F => Meets (K.augmentedQuotient lab pair D) j (.inl f))
    (fun f => by simp [meets_inl])
  have shore := G.sum_degree_shore (univ.filter fun v => assign v = j)
  rw [sum_congr rfl (fun v _ => reg v),sum_const,smul_eq_mul] at shore
  rw [none,card_empty,cut,card_filter_sumType,cutCard]
  by_cases odd : Odd (univ.filter fun v => assign v = j).card
  · obtain ⟨⟨t₀,b₀⟩,ha₀⟩ := (auxOdd j).mpr odd
    have auxCard : (univ.filter fun a : Ty × Fin D =>
        Meets (K.augmentedQuotient lab pair D) j (.inr a)).card = D := by
      have eq : (univ.filter fun a : Ty × Fin D =>
          Meets (K.augmentedQuotient lab pair D) j (.inr a)) =
          (univ : Finset (Fin D)).map ⟨fun n => (t₀,n),fun n n' h => (Prod.mk.inj h).2⟩ := by
        ext ⟨t,n⟩
        simp only [mem_filter,mem_univ,true_and,mem_map]
        rw [meets_inr]
        constructor
        · rintro (h | h)
          · have e : ((t,false) : Ty × Bool) = (t₀,b₀) := auxInj (h.trans ha₀.symm)
            exact ⟨n,by rw [(Prod.mk.inj e).1]; rfl⟩
          · have e : ((t,true) : Ty × Bool) = (t₀,b₀) := auxInj (h.trans ha₀.symm)
            exact ⟨n,by rw [(Prod.mk.inj e).1]; rfl⟩
        · rintro ⟨n',h⟩
          have tn : t₀ = t := (Prod.mk.inj h).1
          rw [← tn]
          cases b₀
          · exact Or.inl ha₀
          · exact Or.inr ha₀
      rw [eq,card_map,card_univ,Fintype.card_fin]
    rw [auxCard]
    obtain ⟨m,hm⟩ := odd
    rw [hm] at shore
    have expand : (2 * m + 1) * D = 2 * (m * D) + D := by ring
    rw [expand] at shore
    exact ⟨(m * D : ℕ) + D - G.inducedEdgeCount (univ.filter fun v => assign v = j),by omega⟩
  · have auxZero : (univ.filter fun a : Ty × Fin D =>
        Meets (K.augmentedQuotient lab pair D) j (.inr a)).card = 0 := by
      rw [card_eq_zero,filter_eq_empty_iff]
      rintro ⟨t,n⟩ _ h
      rcases (meets_inr K lab pair D j t n).mp h with h | h
      · exact odd ((auxOdd j).mp ⟨(t,false),h⟩)
      · exact odd ((auxOdd j).mp ⟨(t,true),h⟩)
    rw [auxZero]
    obtain ⟨m,hm⟩ := Nat.not_odd_iff_even.mp odd
    rw [hm] at shore
    have expand : (m + m) * D = 2 * (m * D) := by ring
    rw [expand] at shore
    exact ⟨(m * D : ℕ) - G.inducedEdgeCount (univ.filter fun v => assign v = j),by omega⟩

end Overfull.V64
