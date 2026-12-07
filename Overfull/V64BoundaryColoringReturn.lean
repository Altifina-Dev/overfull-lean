import Overfull.V64BoundaryColoringComponents
import Overfull.V64BoundaryCompletionReturnEdges

/-! Returning the edges set aside, in the proof of Theorem 4.1 (TeX lines
2625–2643), for the detached graph `J*` with its final assignment. The
crossing copies of `J*` are colored, with coverage parity `p_j` at every
combined label `j`. The copies that are not crossing are returned in three
steps: the internal copies outside the large links, which have an end in
`U`, receive selected colors greedily; the copies from `U` to private ends
receive colors still missing at their end in `U`; the copies set aside when
labels were combined, which have both ends outside `U`, are colored greedily
with all colors. Both ends of a returned copy have the same combined label,
so the coverage parities are unchanged. -/

namespace Overfull.V64

open Finset
open scoped Classical

/-- The set of the elements with a property. -/
theorem exists_finset_mem_iff {α : Type*} [Fintype α] (p : α → Prop) :
    ∃ s : Finset α, ∀ x, x ∈ s ↔ p x :=
  ⟨univ.filter p,fun x => by
    rw [mem_filter]
    exact and_iff_right (mem_univ _)⟩

/-- Membership in a union, for any way of deciding equality. -/
theorem mem_union_inst {α : Type*} {d : DecidableEq α} {s t : Finset α} {x : α} :
    x ∈ s ∪ t ↔ x ∈ s ∨ x ∈ t := mem_union

/-- Membership in a difference, for any way of deciding equality. -/
theorem mem_sdiff_inst {α : Type*} {d : DecidableEq α} {s t : Finset α} {x : α} :
    x ∈ s \ t ↔ x ∈ s ∧ x ∉ t := mem_sdiff

namespace BoundaryData

variable {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E} {k : ℕ}
  {part : V → Option (Fin k)} {a : ℝ} {D : ℕ} {S : BoundaryData G part a D} {r : ℕ}

/-- From a coloring of the crossing copies of `J*` with coverage parity `p_j`
at every combined label `j` to the boundary coloring of `J`. The set `Sel`
consists of the selected colors, at least `s` in number, and all selected
crossing copies lie in a graph of maximum degree `d`; `reserve` is the third
inequality of (4.4). -/
theorem Valid.boundaryColoring_of_crossing (h : S.Valid r) (hD : 0 < D) (k5 : k ≤ 5)
    (reg : G.Regular D) (mult : G.MultiplicityLE r) (one : 1 ≤ a * D)
    (smallU : (r : ℝ) * (univ.filter fun v => part v = none).card ≤ a * D)
    (lowJ : ∀ v, part v ≠ none → ((G.boundaryGraph part).degree v : ℝ) ≤ a * D)
    (fewEdges : (r : ℝ) * (G.boundaryCopies part).card ≤ a * (D : ℝ) ^ 2)
    (ratio : 5 * (r : ℝ) < a * D) (small : 2 * a * D < D)
    (Sel : Finset (Fin D)) (d s : ℕ) (c : ↥(G.boundaryCopies part) → Fin D)
    (proper : (G.detachedBoundary part a D).ProperOn S.crossing c)
    (selectedDegree : ∀ w, ((S.crossing.filter fun e => c e ∈ Sel).filter
      ((G.detachedBoundary part a D).Incident w)).card ≤ d)
    (enough : s ≤ Sel.card) (reserve : 2 * (d : ℝ) + 82 * a * D < s)
    (parity : ∀ ℓ x, ((G.detachedBoundary part a D).coveredIn S.crossing c x
      (univ.filter fun w => S.final w = ℓ)).card % 2 = S.parity ℓ) :
    G.BoundaryColoring D part := by
  have aD : 0 ≤ a * D := le_trans zero_le_one one
  have apos : 0 ≤ a := by
    by_contra neg
    have Dpos : (0 : ℝ) < D := by exact_mod_cast hD
    have negative : a * D < 0 := mul_neg_of_neg_of_pos (not_le.mp neg) Dpos
    linarith
  have notCross (e : ↥(G.boundaryCopies part)) (he : e ∉ S.crossing) :
      S.final ((G.detachedBoundary part a D).ends e).1 =
        S.final ((G.detachedBoundary part a D).ends e).2 := by
    by_contra ne
    exact he (mem_crossing.mpr ne)
  -- the three sets of returned copies
  obtain ⟨I₁,memI₁⟩ : ∃ I₁ : Finset ↥(G.boundaryCopies part), ∀ e, e ∈ I₁ ↔
      e ∉ S.crossing ∧ e ∉ (G.boundaryGraph part).largeCopies part a D ∧
        (G.detachedBoundaryLabel part a D ((G.detachedBoundary part a D).ends e).1 = none ∨
          G.detachedBoundaryLabel part a D ((G.detachedBoundary part a D).ends e).2 = none) :=
    exists_finset_mem_iff _
  obtain ⟨I₂,memI₂⟩ : ∃ I₂ : Finset ↥(G.boundaryCopies part), ∀ e, e ∈ I₂ ↔
      e ∉ S.crossing ∧ e ∈ (G.boundaryGraph part).largeCopies part a D :=
    exists_finset_mem_iff _
  obtain ⟨I₃,memI₃⟩ : ∃ I₃ : Finset ↥(G.boundaryCopies part), ∀ e, e ∈ I₃ ↔
      e ∉ S.crossing ∧
        G.detachedBoundaryLabel part a D ((G.detachedBoundary part a D).ends e).1 ≠ none ∧
          G.detachedBoundaryLabel part a D ((G.detachedBoundary part a D).ends e).2 ≠ none :=
    exists_finset_mem_iff _
  have cover (e : ↥(G.boundaryCopies part)) :
      ((e ∈ S.crossing ∨ e ∈ I₁) ∨ e ∈ I₂) ∨ e ∈ I₃ := by
    by_cases eX : e ∈ S.crossing
    · exact Or.inl (Or.inl (Or.inl eX))
    by_cases eL : e ∈ (G.boundaryGraph part).largeCopies part a D
    · exact Or.inl (Or.inr ((memI₂ e).mpr ⟨eX,eL⟩))
    by_cases eU :
        G.detachedBoundaryLabel part a D ((G.detachedBoundary part a D).ends e).1 = none ∨
          G.detachedBoundaryLabel part a D ((G.detachedBoundary part a D).ends e).2 = none
    · exact Or.inl (Or.inl (Or.inr ((memI₁ e).mpr ⟨eX,eL,eU⟩)))
    · exact Or.inr
        ((memI₃ e).mpr ⟨eX,fun none => eU (Or.inl none),fun none => eU (Or.inr none)⟩)
  -- the internal copies outside the large links
  have disjoint₁ : Disjoint S.crossing I₁ :=
    disjoint_left.mpr fun e eX eI => ((memI₁ e).mp eI).1 eX
  have internalDegree : ∀ e ∈ I₁, ∀ w, (G.detachedBoundary part a D).Incident w e →
      ((I₁.filter ((G.detachedBoundary part a D).Incident w)).card : ℝ) ≤ 41 * a * D := by
    intro _ _ w _
    by_cases hw : G.detachedBoundaryLabel part a D w = none
    · obtain ⟨u,rfl,hu⟩ := ((G.boundaryGraph part).detachedLabel_eq_none part a D).mp hw
      have sub : I₁.filter ((G.detachedBoundary part a D).Incident (Sum.inl u)) ⊆
          (G.detachedBoundary part a D).outsideLarge (G.detachedBoundaryLabel part a D) a D
            (Sum.inl u) := by
        intro f hf
        obtain ⟨fI,inc⟩ := mem_filter.mp hf
        rw [(G.boundaryGraph part).detached_outsideLarge part a D hu a D]
        exact ((G.boundaryGraph part).mem_outsideLarge_iff part a D hu).mpr
          ⟨((G.boundaryGraph part).detached_incident_exceptional part a D hu).mp inc,
            ((memI₁ f).mp fI).2.1⟩
      have le : ((I₁.filter ((G.detachedBoundary part a D).Incident (Sum.inl u))).card : ℝ) ≤
          ((G.detachedBoundary part a D).outsideLarge (G.detachedBoundaryLabel part a D) a D
            (Sum.inl u)).card := by
        exact_mod_cast card_le_card sub
      exact le.trans (G.detachedBoundary_outsideLarge part a mult smallU k5 aD hw)
    · have le : ((I₁.filter ((G.detachedBoundary part a D).Incident w)).card : ℝ) ≤
          (G.detachedBoundary part a D).degree w := by
        exact_mod_cast (G.detachedBoundary part a D).card_filter_incident_le I₁ w
      have deg := G.detachedBoundary_degree_le part a one lowJ hw
      linarith
  obtain ⟨c₁,proper₁,agree₁,_⟩ := (G.detachedBoundary part a D).return_internal_selected
    S.crossing I₁ disjoint₁ c proper Sel d s apos selectedDegree internalDegree enough reserve
  -- the copies from `U` to private ends
  have ends₂ : ∀ e ∈ I₂, ∃ u x, (G.detachedBoundary part a D).Joins u x e ∧
      (G.detachedBoundary part a D).degree u ≤ D ∧
        (G.detachedBoundary part a D).degree x ≤ 1 := by
    intro e he
    have mem := ((memI₂ e).mp he).2
    rcases (G.boundaryGraph part).largeCopies_ends part a D mem with ⟨first,_⟩ | ⟨first,second⟩
    · exact ⟨Sum.inl ((G.boundaryGraph part).ends e).1,Sum.inr ⟨e,mem⟩,
        Or.inl ((G.boundaryGraph part).detachmentEnds_of_first part a D mem first),
        le_of_eq (G.detachedBoundary_degree_exceptional part a reg
          (w := Sum.inl ((G.boundaryGraph part).ends e).1) first),
        le_of_eq (G.detachedBoundary_degree_private part a D ⟨e,mem⟩)⟩
    · exact ⟨Sum.inl ((G.boundaryGraph part).ends e).2,Sum.inr ⟨e,mem⟩,
        Or.inr ((G.boundaryGraph part).detachmentEnds_of_second part a D mem first),
        le_of_eq (G.detachedBoundary_degree_exceptional part a reg
          (w := Sum.inl ((G.boundaryGraph part).ends e).2) second),
        le_of_eq (G.detachedBoundary_degree_private part a D ⟨e,mem⟩)⟩
  obtain ⟨c₂,proper₂,agree₂⟩ := (G.detachedBoundary part a D).return_private_ends
    _ I₂ c₁ proper₁ ends₂
  -- the copies set aside when labels were combined
  have low₃ : ∀ e ∈ I₃, ∀ w, (G.detachedBoundary part a D).Incident w e →
      ((G.detachedBoundary part a D).degree w : ℝ) ≤ a * D := by
    intro e he w inc
    obtain ⟨_,l1,l2⟩ := (memI₃ e).mp he
    rcases inc with eq | eq
    · rw [eq]
      exact G.detachedBoundary_degree_le part a one lowJ l1
    · rw [eq]
      exact G.detachedBoundary_degree_le part a one lowJ l2
  obtain ⟨c₃,proper₃,agree₃⟩ := (G.detachedBoundary part a D).return_combined
    _ I₃ c₂ proper₂ low₃ small
  obtain ⟨F,all,properF⟩ : ∃ F : Finset ↥(G.boundaryCopies part), (∀ e, e ∈ F) ∧
      (G.detachedBoundary part a D).ProperOn F c₃ := by
    refine ⟨_,fun e => ?_,proper₃⟩
    rw [mem_union_inst,mem_union_inst,mem_union_inst]
    exact cover e
  have properAll : (G.detachedBoundary part a D).Proper c₃ :=
    fun _ e f ie i same => properF (all e) (all f) ie i same
  have agree (e : ↥(G.boundaryCopies part)) (he : e ∈ S.crossing) : c₃ e = c e :=
    (agree₃ e (mem_union_inst.mpr (Or.inl (mem_union_inst.mpr (Or.inl he))))).trans
      ((agree₂ e (mem_union_inst.mpr (Or.inl he))).trans (agree₁ e he))
  -- the coverage parities
  apply h.boundaryColoring_of_full hD k5 reg mult one smallU lowJ fewEdges ratio c₃ properAll
  intro ℓ x
  obtain ⟨T,hT⟩ : ∃ T : Finset (G.DetachedBoundaryVertex part a D),
      T = univ.filter fun w => S.final w = ℓ := ⟨_,rfl⟩
  have memT (w : G.DetachedBoundaryVertex part a D) : w ∈ T ↔ S.final w = ℓ := by
    rw [hT,mem_filter]
    exact and_iff_right (mem_univ _)
  have par := (G.detachedBoundary part a D).extension_parity (F := S.crossing) (F' := F)
    (fun e _ => all e) c c₃ agree properF x T (fun e he hor => by
      have eq := notCross e (mem_sdiff_inst.mp he).2
      rw [memT,memT] at hor ⊢
      rcases hor with h1 | h2
      · exact ⟨h1,eq.symm.trans h1⟩
      · exact ⟨eq.trans h2,h2⟩)
  have count : (G.detachedBoundary part a D).coverCount c₃ x (fun w => S.final w = ℓ) =
      ((G.detachedBoundary part a D).coveredIn F c₃ x T).card := by
    unfold Multigraph.coverCount
    congr 1
    ext w
    rw [mem_filter_inst,(G.detachedBoundary part a D).mem_coveredIn,memT]
    constructor
    · rintro ⟨_,fin,e,inc,ce⟩
      exact ⟨fin,e,all e,inc,ce⟩
    · rintro ⟨fin,e,_,inc,ce⟩
      exact ⟨mem_univ _,fin,e,inc,ce⟩
  rw [count,par,hT]
  exact parity ℓ x

end BoundaryData

end Overfull.V64
