import Overfull.V64BoundaryQuotientData
import Overfull.V64BoundaryCompletionQuotientSlack
import Overfull.V64CompletionBoundary

/-! Augmented edge sets in the quotient `Q` of the proof of Theorem 4.1
(TeX lines 2455–2462). A set `X` of copies of `J*` is augmented by one
auxiliary edge of each type. If the crossing copies of `X` have parity `p_j`
at every label `j`, the image of the augmented set in `Q` is Eulerian: "at
label `j`, its original crossing degree has parity `p_j`, and the auxiliary
edge adds one incidence exactly when `p_j = 1`". This applies to the sampled
matchings and to the realized color classes. -/

namespace Overfull.V64

open Finset ContractCircuit Forbidden
open scoped Classical

namespace BoundaryData

variable {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E} {k : ℕ}
  {part : V → Option (Fin k)} {a : ℝ} {D : ℕ} (S : BoundaryData G part a D)
  (paths : List (Σ x y : G.CombinedLabel part a D, (Crossings.recordGraph S.T₀).Walk x y))

/-- The crossing copies of `X` together with the auxiliary edge of index `n`
of every type. -/
noncomputable def augmented (X : Finset ↥(G.boundaryCopies part)) (n : Fin D) :
    Finset (↥S.crossing ⊕ PairType paths × Fin D) :=
  univ.filter fun x => Sum.elim (fun f : ↥S.crossing => f.val ∈ X)
    (fun tn : PairType paths × Fin D => tn.2 = n) x

variable {S} {paths}

theorem inl_mem_augmented {X : Finset ↥(G.boundaryCopies part)} {n : Fin D}
    {f : ↥S.crossing} : (Sum.inl f) ∈ S.augmented paths X n ↔ f.val ∈ X := by
  unfold augmented
  rw [mem_filter]
  exact and_iff_right (mem_univ _)

theorem inr_mem_augmented {X : Finset ↥(G.boundaryCopies part)} {n : Fin D}
    {tn : PairType paths × Fin D} : (Sum.inr tn) ∈ S.augmented paths X n ↔ tn.2 = n := by
  unfold augmented
  rw [mem_filter]
  exact and_iff_right (mem_univ _)

/-- The parity `p_j` is zero or one. -/
theorem parity_lt_two (j : G.CombinedLabel part a D) : S.parity j < 2 := by
  unfold parity Crossings.labelParity
  exact Nat.mod_lt _ (by decide)

/-- No edge of `Q` is a loop. -/
theorem quotient_loopless (distinct : ∀ P ∈ paths, P.1 ≠ P.2.1)
    (e : ↥S.crossing ⊕ PairType paths × Fin D) :
    ((S.crossingGraph.augmentedQuotient S.final (pairOf paths) D).left e).1 ≠
      ((S.crossingGraph.augmentedQuotient S.final (pairOf paths) D).right e).1 := by
  rcases e with f | ⟨t,n⟩
  · exact S.crossingGraph_crossing f
  · exact distinct t.val (List.mem_toFinset.mp t.property)

/-- An edge of `Q` lies in the edge cut of a single label exactly if it has
an end at that label. -/
theorem crossing_atLabel_iff (distinct : ∀ P ∈ paths, P.1 ≠ P.2.1)
    (j : G.CombinedLabel part a D) (e : ↥S.crossing ⊕ PairType paths × Fin D) :
    Crossing (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) (atLabel j) e ↔
      Meets (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) j e := by
  have hl : atLabel j ((S.crossingGraph.augmentedQuotient S.final (pairOf paths) D).left e).1 =
      true ↔ ((S.crossingGraph.augmentedQuotient S.final (pairOf paths) D).left e).1 = j := by
    simp [atLabel]
  have hr : atLabel j
      ((S.crossingGraph.augmentedQuotient S.final (pairOf paths) D).right e).1 = true ↔
      ((S.crossingGraph.augmentedQuotient S.final (pairOf paths) D).right e).1 = j := by
    simp [atLabel]
  have loop := quotient_loopless distinct e
  constructor
  · intro c
    by_cases l : ((S.crossingGraph.augmentedQuotient S.final (pairOf paths) D).left e).1 = j
    · exact Or.inl l
    · right
      by_contra r
      refine c ?_
      rw [Bool.eq_false_iff.mpr fun x => l (hl.mp x),
        Bool.eq_false_iff.mpr fun x => r (hr.mp x)]
  · rintro (l | r) c
    · have other : atLabel j
          ((S.crossingGraph.augmentedQuotient S.final (pairOf paths) D).right e).1 = true := by
        rw [← c]
        exact hl.mpr l
      exact loop (l.trans (hr.mp other).symm)
    · have other : atLabel j
          ((S.crossingGraph.augmentedQuotient S.final (pairOf paths) D).left e).1 = true := by
        rw [c]
        exact hr.mpr r
      exact loop ((hl.mp other).trans r.symm)

/-- The crossing copies of `X` with an end at the label `j`. -/
theorem card_real_meets (X : Finset ↥(G.boundaryCopies part)) (j : G.CombinedLabel part a D) :
    (univ.filter fun f : ↥S.crossing => f.val ∈ X ∧
      Meets (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) j (.inl f)).card =
      Crossings.crossCount (G.detachedBoundary part a D) S.final X j := by
  unfold Crossings.crossCount
  have eq : (univ.filter fun f : ↥S.crossing => f.val ∈ X ∧
      Meets (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) j (.inl f)).map
        ⟨Subtype.val,Subtype.val_injective⟩ =
      X.filter (Crossings.InCut (G.detachedBoundary part a D) S.final {j}) := by
    ext e
    rw [mem_map,mem_filter]
    constructor
    · rintro ⟨f,hf,eq⟩
      have same : f.val = e := eq
      obtain ⟨_,inX,meets⟩ := mem_filter.mp hf
      rw [← same]
      exact ⟨inX,Crossings.inCut_singleton.mpr ⟨S.crossingGraph_crossing f,meets⟩⟩
    · rintro ⟨inX,cut⟩
      have both := Crossings.inCut_singleton.mp cut
      exact ⟨⟨e,mem_filter.mpr ⟨mem_univ _,both.1⟩⟩,
        mem_filter.mpr ⟨mem_univ _,inX,both.2⟩,rfl⟩
  rw [← eq,card_map]

/-- The auxiliary edges of index `n` with an end at the label `j`: one if
`p_j = 1`, none otherwise. -/
theorem card_aux_meets (distinct : ∀ P ∈ paths, P.1 ≠ P.2.1)
    (oddEnd : ∀ j, S.parity j = 1 → ∃! P, P ∈ paths ∧ (j = P.1 ∨ j = P.2.1))
    (ends : ∀ P ∈ paths, S.parity P.1 = 1 ∧ S.parity P.2.1 = 1) (n : Fin D)
    (j : G.CombinedLabel part a D) :
    (univ.filter fun tn : PairType paths × Fin D => tn.2 = n ∧
      Meets (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) j (.inr tn)).card =
      S.parity j := by
  have inj := auxInj distinct oddEnd ends
  have meetsIff (t : PairType paths) (n' : Fin D) :
      Meets (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) j (.inr (t,n')) ↔
        (pairOf paths t).1 = j ∨ (pairOf paths t).2 = j := Iff.rfl
  by_cases odd : S.parity j = 1
  · obtain ⟨P,⟨mem,side⟩,_⟩ := oddEnd j odd
    obtain ⟨t₀,b₀,ha₀⟩ : ∃ (t₀ : PairType paths) (b₀ : Bool),
        augmentLabel S.final (pairOf paths) (.inr (t₀,b₀)) = j := by
      rcases side with h | h
      · exact ⟨⟨P,List.mem_toFinset.mpr mem⟩,false,h.symm⟩
      · exact ⟨⟨P,List.mem_toFinset.mpr mem⟩,true,h.symm⟩
    have eq : (univ.filter fun tn : PairType paths × Fin D => tn.2 = n ∧
        Meets (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) j (.inr tn)) =
        {(t₀,n)} := by
      ext ⟨t,n'⟩
      rw [mem_filter,mem_singleton]
      constructor
      · rintro ⟨_,same,meets⟩
        have nn : n' = n := same
        rcases (meetsIff t n').mp meets with h | h
        · have e : ((t,false) : PairType paths × Bool) = (t₀,b₀) := inj (h.trans ha₀.symm)
          rw [(Prod.mk.inj e).1,nn]
        · have e : ((t,true) : PairType paths × Bool) = (t₀,b₀) := inj (h.trans ha₀.symm)
          rw [(Prod.mk.inj e).1,nn]
      · intro h
        have tt : t = t₀ := (Prod.mk.inj h).1
        have nn : n' = n := (Prod.mk.inj h).2
        refine ⟨mem_univ _,nn,(meetsIff t n').mpr ?_⟩
        rw [tt]
        cases b₀
        · exact Or.inl ha₀
        · exact Or.inr ha₀
    rw [eq,card_singleton,odd]
  · have zero : S.parity j = 0 := by
      have lt := parity_lt_two (S := S) j
      omega
    have none : (univ.filter fun tn : PairType paths × Fin D => tn.2 = n ∧
        Meets (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) j (.inr tn)) = ∅ := by
      rw [filter_eq_empty_iff]
      rintro ⟨t,n'⟩ _ ⟨_,meets⟩
      have mem := List.mem_toFinset.mp t.property
      rcases (meetsIff t n').mp meets with h | h
      · have one := (ends t.val mem).1
        have same : t.val.1 = j := h
        rw [same] at one
        exact odd one
      · have one := (ends t.val mem).2
        have same : t.val.2.1 = j := h
        rw [same] at one
        exact odd one
    rw [none,card_empty,zero]

/-- The edges of an augmented set with an end at the label `j`. -/
theorem card_augmented_meets (distinct : ∀ P ∈ paths, P.1 ≠ P.2.1)
    (oddEnd : ∀ j, S.parity j = 1 → ∃! P, P ∈ paths ∧ (j = P.1 ∨ j = P.2.1))
    (ends : ∀ P ∈ paths, S.parity P.1 = 1 ∧ S.parity P.2.1 = 1)
    (X : Finset ↥(G.boundaryCopies part)) (n : Fin D) (j : G.CombinedLabel part a D) :
    ((S.augmented paths X n).filter
      (Meets (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) j)).card =
      Crossings.crossCount (G.detachedBoundary part a D) S.final X j + S.parity j := by
  have whole : (S.augmented paths X n).filter
      (Meets (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) j) =
      univ.filter fun x : ↥S.crossing ⊕ PairType paths × Fin D =>
        Sum.elim (fun f : ↥S.crossing => f.val ∈ X ∧
            Meets (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) j (.inl f))
          (fun tn : PairType paths × Fin D => tn.2 = n ∧
            Meets (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) j (.inr tn)) x := by
    ext x
    rw [mem_filter,mem_filter]
    rcases x with f | tn
    · rw [inl_mem_augmented]
      exact ⟨fun h => ⟨mem_univ _,h⟩,fun h => h.2⟩
    · rw [inr_mem_augmented]
      exact ⟨fun h => ⟨mem_univ _,h⟩,fun h => h.2⟩
  have split : (univ.filter fun x : ↥S.crossing ⊕ PairType paths × Fin D =>
      Sum.elim (fun f : ↥S.crossing => f.val ∈ X ∧
          Meets (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) j (.inl f))
        (fun tn : PairType paths × Fin D => tn.2 = n ∧
          Meets (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) j (.inr tn)) x).card =
      (univ.filter fun f : ↥S.crossing => f.val ∈ X ∧
        Meets (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) j (.inl f)).card +
      (univ.filter fun tn : PairType paths × Fin D => tn.2 = n ∧
        Meets (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) j (.inr tn)).card :=
    card_filter_sum _
  rw [whole,split,card_real_meets X j,card_aux_meets distinct oddEnd ends n j]

/-- The image in `Q` of an augmented set whose crossing copies have the
parities `p_j` is Eulerian. -/
theorem augmented_evenCuts (distinct : ∀ P ∈ paths, P.1 ≠ P.2.1)
    (oddEnd : ∀ j, S.parity j = 1 → ∃! P, P ∈ paths ∧ (j = P.1 ∨ j = P.2.1))
    (ends : ∀ P ∈ paths, S.parity P.1 = 1 ∧ S.parity P.2.1 = 1)
    (X : Finset ↥(G.boundaryCopies part)) (n : Fin D)
    (hX : ∀ j, Crossings.crossCount (G.detachedBoundary part a D) S.final X j % 2 =
      S.parity j) :
    EvenCuts (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D)
      (S.augmented paths X n).val := by
  rw [even_cuts_iff_singletons]
  intro j
  rw [slack_eq_cut]
  have none : ((S.augmented paths X n).filter fun e =>
      Crossing (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) (atLabel j) e ∧
        (fun _ : ↥S.crossing ⊕ PairType paths × Fin D => false) e = true) = ∅ := by
    rw [filter_eq_empty_iff]
    intro e _ h
    exact Bool.false_ne_true h.2
  have cut : (S.augmented paths X n).filter
      (Crossing (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) (atLabel j)) =
      (S.augmented paths X n).filter
        (Meets (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) j) :=
    filter_congr fun e _ => crossing_atLabel_iff distinct j e
  rw [none,card_empty,cut,card_augmented_meets distinct oddEnd ends X n j]
  have par := hX j
  have lt := parity_lt_two (S := S) j
  refine ⟨((Crossings.crossCount (G.detachedBoundary part a D) S.final X j + S.parity j) / 2 :
    ℕ),?_⟩
  have even : (Crossings.crossCount (G.detachedBoundary part a D) S.final X j + S.parity j) % 2 =
      0 := by omega
  have split := Nat.div_add_mod
    (Crossings.crossCount (G.detachedBoundary part a D) S.final X j + S.parity j) 2
  push_cast
  omega

end BoundaryData

end Overfull.V64
