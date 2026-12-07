import Overfull.V64BoundaryColoringParity
import Overfull.V64BoundaryQuotientData

/-! The coverage parities on the components of `Q₀` in the proof of
Theorem 4.1 (TeX lines 2636–2638): "Remove `U` from the assigned sets. Since
every color covers `U`, for each component of `Q₀`, each color now has
coverage parity `∑ |V_i|` on its combined label." A proper edge
`Δ`-coloring of `J*` in which every color has coverage parity `p_j` at every
combined label `j` of the final assignment therefore gives the boundary
coloring. -/

namespace Overfull.V64

open Finset
open scoped Classical

/-- Membership in a filtered set, for any way of deciding the property. -/
theorem mem_filter_inst {α : Type*} {s : Finset α} {p : α → Prop} {d : DecidablePred p}
    {x : α} : x ∈ @Finset.filter α p d s ↔ x ∈ s ∧ p x := Finset.mem_filter

/-- The coverage of a union of labels is the sum of the coverages. -/
theorem sum_coverCount_labels {W F C : Type*} [Fintype W] (H : Multigraph W F) (c : F → C)
    (x : C) {k : ℕ} (lab : W → Option (Fin k)) (I : Finset (Fin k)) :
    ∑ i ∈ I, H.coverCount c x (fun w => lab w = some i) =
      H.coverCount c x (fun w => ∃ i ∈ I, lab w = some i) := by
  unfold Multigraph.coverCount
  rw [← card_biUnion]
  · congr 1
    ext w
    rw [mem_biUnion,mem_filter_inst]
    constructor
    · rintro ⟨i,hi,hw⟩
      obtain ⟨_,lw,cov⟩ := mem_filter_inst.mp hw
      exact ⟨mem_univ _,⟨i,hi,lw⟩,cov⟩
    · rintro ⟨_,⟨i,hi,lw⟩,cov⟩
      exact ⟨i,hi,mem_filter_inst.mpr ⟨mem_univ _,lw,cov⟩⟩
  · intro i _ i' _ ne
    exact disjoint_left.mpr fun w h1 h2 =>
      ne (Option.some.inj (((mem_filter_inst.mp h1).2.1).symm.trans (mem_filter_inst.mp h2).2.1))

/-- The vertices of a union of classes. -/
theorem sum_card_classes {V : Type*} [Fintype V] {k : ℕ} (part : V → Option (Fin k))
    (I : Finset (Fin k)) :
    ∑ i ∈ I, (univ.filter fun v => part v = some i).card =
      (univ.filter fun v => ∃ i ∈ I, part v = some i).card := by
  rw [← card_biUnion]
  · congr 1
    ext v
    rw [mem_biUnion,mem_filter_inst]
    constructor
    · rintro ⟨i,hi,hv⟩
      exact ⟨mem_univ _,i,hi,(mem_filter_inst.mp hv).2⟩
    · rintro ⟨_,i,hi,pv⟩
      exact ⟨i,hi,mem_filter_inst.mpr ⟨mem_univ _,pv⟩⟩
  · intro i _ i' _ ne
    exact disjoint_left.mpr fun v h1 h2 =>
      ne (Option.some.inj (((mem_filter_inst.mp h1).2).symm.trans (mem_filter_inst.mp h2).2))

namespace BoundaryData

variable {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E} {k : ℕ}
  {part : V → Option (Fin k)} {a : ℝ} {D : ℕ} {S : BoundaryData G part a D} {r : ℕ}

/-- A vertex of `J*` with an original label has the combined label of that
label in the final assignment. -/
theorem Valid.final_of_label (h : S.Valid r) {w : G.DetachedBoundaryVertex part a D}
    {i : Fin k} (hw : G.detachedBoundaryLabel part a D w = some i) :
    S.final w = (G.detachedBoundary part a D).combinedLabel
      (G.detachedBoundaryLabel part a D) a D i := by
  rw [h.final_recipient]
  exact h.assignV_core hw

/-- From a proper coloring of `J*` in which every color has coverage parity
`p_j` at every combined label `j` to the boundary coloring of `J`. -/
theorem Valid.boundaryColoring_of_full (h : S.Valid r) (hD : 0 < D) (k5 : k ≤ 5)
    (reg : G.Regular D) (mult : G.MultiplicityLE r) (one : 1 ≤ a * D)
    (smallU : (r : ℝ) * (univ.filter fun v => part v = none).card ≤ a * D)
    (lowJ : ∀ v, part v ≠ none → ((G.boundaryGraph part).degree v : ℝ) ≤ a * D)
    (fewEdges : (r : ℝ) * (G.boundaryCopies part).card ≤ a * (D : ℝ) ^ 2)
    (ratio : 5 * (r : ℝ) < a * D)
    (c : ↥(G.boundaryCopies part) → Fin D) (proper : (G.detachedBoundary part a D).Proper c)
    (full : ∀ ℓ x, (G.detachedBoundary part a D).coverCount c x
      (fun w => S.final w = ℓ) % 2 = S.parity ℓ) :
    G.BoundaryColoring D part := by
  apply G.boundaryColoring_of_components part hD k5 reg mult one smallU lowJ fewEdges ratio c
    proper
  intro j x
  obtain ⟨ℓ,hℓ⟩ : ∃ ℓ : G.CombinedLabel part a D, ℓ = (G.detachedBoundary part a D).combinedLabel
      (G.detachedBoundaryLabel part a D) a D j := ⟨_,rfl⟩
  have reach (i : Fin k) : (G.boundarySwitchGraph part a D).Reachable j i ↔
      (G.detachedBoundary part a D).combinedLabel (G.detachedBoundaryLabel part a D) a D i =
        ℓ := by
    rw [hℓ]
    exact (G.detachedBoundary_combinedLabel_eq_iff part (i := j) (j := i)).symm.trans eq_comm
  have covers : ∀ w, G.detachedBoundaryLabel part a D w = none →
      ∃ e, (G.detachedBoundary part a D).Incident w e ∧ c e = x :=
    fun w hw => Multigraph.covers_of_degree _ proper
      (G.detachedBoundary_degree_exceptional part a reg hw) x
  -- the coverage of the labelled vertices of the component
  have labelled : ∑ i ∈ univ.filter (fun i => (G.boundarySwitchGraph part a D).Reachable j i),
      (G.detachedBoundary part a D).coverCount c x
        (fun w => G.detachedBoundaryLabel part a D w = some i) =
      (G.detachedBoundary part a D).coverCount c x
        (fun w => G.detachedBoundaryLabel part a D w ≠ none ∧ S.final w = ℓ) := by
    rw [sum_coverCount_labels]
    apply Multigraph.coverCount_congr
    intro w
    constructor
    · rintro ⟨i,hi,lw⟩
      refine ⟨fun none => Option.some_ne_none i (lw.symm.trans none),?_⟩
      rw [h.final_of_label lw]
      exact (reach i).mp (mem_filter_inst.mp hi).2
    · rintro ⟨ne,fin⟩
      obtain ⟨i,lw⟩ := Option.ne_none_iff_exists'.mp ne
      rw [h.final_of_label lw] at fin
      exact ⟨i,mem_filter_inst.mpr ⟨mem_univ _,(reach i).mpr fin⟩,lw⟩
  -- the coverage of the whole combined label
  have split : (G.detachedBoundary part a D).coverCount c x (fun w => S.final w = ℓ) =
      (univ.filter fun w : G.DetachedBoundaryVertex part a D =>
        G.detachedBoundaryLabel part a D w = none ∧ S.final w = ℓ).card +
      (G.detachedBoundary part a D).coverCount c x
        (fun w => G.detachedBoundaryLabel part a D w ≠ none ∧ S.final w = ℓ) := by
    unfold Multigraph.coverCount
    rw [← card_union_of_disjoint]
    · congr 1
      ext w
      rw [mem_union,mem_filter_inst,mem_filter_inst,mem_filter_inst]
      constructor
      · rintro ⟨_,fin,cov⟩
        by_cases none : G.detachedBoundaryLabel part a D w = none
        · exact Or.inl ⟨mem_univ _,none,fin⟩
        · exact Or.inr ⟨mem_univ _,⟨none,fin⟩,cov⟩
      · rintro (⟨_,none,fin⟩ | ⟨_,⟨_,fin⟩,cov⟩)
        · exact ⟨mem_univ _,fin,covers w none⟩
        · exact ⟨mem_univ _,fin,cov⟩
    · exact disjoint_left.mpr fun w h1 h2 => (mem_filter_inst.mp h2).2.1.1 (mem_filter_inst.mp h1).2.1
  -- the vertices of `U` in the combined label
  have exceptional : (univ.filter fun w : G.DetachedBoundaryVertex part a D =>
      G.detachedBoundaryLabel part a D w = none ∧ S.final w = ℓ).card =
      (univ.filter fun v : V => part v = none ∧ S.assignV v = ℓ).card := by
    have eq : (univ.filter fun w : G.DetachedBoundaryVertex part a D =>
        G.detachedBoundaryLabel part a D w = none ∧ S.final w = ℓ) =
        (univ.filter fun v : V => part v = none ∧ S.assignV v = ℓ).map
          ⟨Sum.inl,Sum.inl_injective⟩ := by
      ext w
      rw [mem_filter_inst,mem_map]
      constructor
      · rintro ⟨_,none,fin⟩
        obtain ⟨u,rfl,pu⟩ := ((G.boundaryGraph part).detachedLabel_eq_none part a D).mp none
        exact ⟨u,mem_filter_inst.mpr ⟨mem_univ _,pu,fin⟩,rfl⟩
      · rintro ⟨u,hu,eq⟩
        have same : Sum.inl u = w := eq
        rw [← same]
        obtain ⟨_,pu,fin⟩ := mem_filter_inst.mp hu
        exact ⟨mem_univ _,pu,fin⟩
    rw [eq,card_map]
  -- the vertices of `G` assigned to the combined label
  have classes : ∑ i ∈ univ.filter (fun i => (G.boundarySwitchGraph part a D).Reachable j i),
      (univ.filter fun v => part v = some i).card =
      (univ.filter fun v : V => part v ≠ none ∧ S.assignV v = ℓ).card := by
    rw [sum_card_classes]
    congr 1
    ext v
    rw [mem_filter_inst,mem_filter_inst]
    constructor
    · rintro ⟨_,i,hi,pv⟩
      refine ⟨mem_univ _,fun none => Option.some_ne_none i (pv.symm.trans none),?_⟩
      rw [h.assignV_core pv]
      exact (reach i).mp (mem_filter_inst.mp hi).2
    · rintro ⟨_,ne,fin⟩
      obtain ⟨i,pv⟩ := Option.ne_none_iff_exists'.mp ne
      rw [h.assignV_core pv] at fin
      exact ⟨mem_univ _,i,mem_filter_inst.mpr ⟨mem_univ _,(reach i).mpr fin⟩,pv⟩
  have assigned : (univ.filter fun v : V => S.assignV v = ℓ).card =
      (univ.filter fun v : V => part v = none ∧ S.assignV v = ℓ).card +
      (univ.filter fun v : V => part v ≠ none ∧ S.assignV v = ℓ).card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext v
      rw [mem_union,mem_filter_inst,mem_filter_inst,mem_filter_inst]
      constructor
      · rintro ⟨_,fin⟩
        by_cases none : part v = none
        · exact Or.inl ⟨mem_univ _,none,fin⟩
        · exact Or.inr ⟨mem_univ _,none,fin⟩
      · rintro (⟨_,_,fin⟩ | ⟨_,_,fin⟩)
        · exact ⟨mem_univ _,fin⟩
        · exact ⟨mem_univ _,fin⟩
    · exact disjoint_left.mpr fun v h1 h2 => (mem_filter_inst.mp h2).2.1 (mem_filter_inst.mp h1).2.1
  have par : (G.detachedBoundary part a D).coverCount c x (fun w => S.final w = ℓ) % 2 =
      (univ.filter fun v : V => S.assignV v = ℓ).card % 2 := full ℓ x
  rw [labelled,classes]
  rw [split,exceptional,assigned] at par
  omega

end BoundaryData

end Overfull.V64
