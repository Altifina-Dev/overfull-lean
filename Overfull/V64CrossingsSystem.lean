import Overfull.V64CrossingsColors

/-! Counting in a realized assignment of colors (TeX lines 2377–2406). The
colors are the elements of `Fin Δ`. A color is assigned to a record or left
blank, and the colors assigned to records have pairwise disjoint matchings
that realize their records. The colored edges of a category number at most
the colors whose record lists the category, and the colored crossing edges
at a vertex `u` of `W` number at least the colors whose record has an entry
at `u`: "if a retained sampled matching crosses at `u ∈ W`, its record
meets `W` and lists this incidence. Realization preserves it." -/

namespace Overfull.V64.Crossings

open Finset
open scoped Classical

variable {V E L : Type*}

/-- A realized assignment of the colors of `Fin D`: the color `c` is assigned
to the record `recOf c` or left blank, the edges colored `c` are `cls c`,
each assigned color realizes its record, a blank color has no edges, and
different colors have disjoint sets of edges. -/
structure ColorSystem (G : Multigraph V E) (lab : V → L) (W : Finset V) (D : ℕ)
    (recOf : Fin D → Option (Finset (Cat V L))) (cls : Fin D → Finset E) : Prop where
  realizes : ∀ c T, recOf c = some T → Realizes G lab W (cls c) T
  blank : ∀ c, recOf c = none → cls c = ∅
  disjoint : ∀ c c', c ≠ c' → Disjoint (cls c) (cls c')

/-- The colors whose record has a property `P` are counted record by
record. -/
theorem card_colors_with {α : Type*} [DecidableEq α] {D : ℕ} (recOf : Fin D → Option α)
    (𝒯 : Finset α)
    (hin : ∀ c T, recOf c = some T → T ∈ 𝒯) (P : α → Prop) [DecidablePred P] :
    (univ.filter fun c => ∃ T, recOf c = some T ∧ P T).card =
      ∑ T ∈ 𝒯.filter P, (univ.filter fun c => recOf c = some T).card := by
  have disj : ((𝒯.filter P : Finset α) : Set α).PairwiseDisjoint
      fun T => univ.filter fun c => recOf c = some T := by
    intro T _ T' _ ne
    apply Finset.disjoint_left.mpr
    intro c h1 h2
    exact ne (Option.some.inj ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
  rw [← card_biUnion disj]
  congr 1
  ext c
  rw [mem_filter,mem_biUnion]
  constructor
  · rintro ⟨_,T,hrec,hP⟩
    exact ⟨T,mem_filter.mpr ⟨hin c T hrec,hP⟩,mem_filter.mpr ⟨mem_univ c,hrec⟩⟩
  · rintro ⟨T,hT,hc⟩
    exact ⟨mem_univ c,T,(mem_filter.mp hc).2,(mem_filter.mp hT).2⟩

namespace ColorSystem

variable {G : Multigraph V E} {lab : V → L} {W : Finset V} {D : ℕ}
  {recOf : Fin D → Option (Finset (Cat V L))} {cls : Fin D → Finset E}

/-- A colored edge has a color that is assigned to a record. -/
theorem assigned_of_mem (h : ColorSystem G lab W D recOf cls) {c : Fin D} {e : E}
    (he : e ∈ cls c) : ∃ T, recOf c = some T := by
  rcases hrec : recOf c with _ | T
  · rw [h.blank c hrec] at he
    exact absurd he (notMem_empty _)
  · exact ⟨T,rfl⟩

/-- The colored edges of a category `A` are at most as many as the colors
whose record lists `A`: each such color uses one edge of `A`. -/
theorem colored_category_le [Fintype E] (h : ColorSystem G lab W D recOf cls) (A : Cat V L) :
    ((catClass G lab W A).filter fun e => ∃ c, e ∈ cls c).card ≤
      (univ.filter fun c => ∃ T, recOf c = some T ∧ A ∈ T).card := by
  have sub : ((catClass G lab W A).filter fun e => ∃ c, e ∈ cls c) ⊆
      (univ.filter fun c => ∃ T, recOf c = some T ∧ A ∈ T).biUnion
        fun c => cls c ∩ catClass G lab W A := by
    intro e he
    obtain ⟨hcl,c,hc⟩ := mem_filter.mp he
    obtain ⟨T,hrec⟩ := h.assigned_of_mem hc
    have mem := (h.realizes c T hrec).mem_record hc
    rw [(mem_catClass.mp hcl).2] at mem
    exact mem_biUnion.mpr ⟨c,mem_filter.mpr ⟨mem_univ c,T,hrec,mem⟩,mem_inter.mpr ⟨hc,hcl⟩⟩
  calc ((catClass G lab W A).filter fun e => ∃ c, e ∈ cls c).card
      ≤ ((univ.filter fun c => ∃ T, recOf c = some T ∧ A ∈ T).biUnion
          fun c => cls c ∩ catClass G lab W A).card := card_le_card sub
    _ ≤ ∑ c ∈ univ.filter (fun c => ∃ T, recOf c = some T ∧ A ∈ T),
          (cls c ∩ catClass G lab W A).card := card_biUnion_le
    _ ≤ (univ.filter fun c => ∃ T, recOf c = some T ∧ A ∈ T).card • 1 := by
        apply sum_le_card_nsmul
        intro c hc
        obtain ⟨_,T,hrec,_⟩ := mem_filter.mp hc
        apply card_le_one.mpr
        intro e he f hf
        exact (h.realizes c T hrec).inj (mem_coe.mpr (mem_inter.mp he).1)
          (mem_coe.mpr (mem_inter.mp hf).1)
          ((mem_catClass.mp (mem_inter.mp he).2).2.trans
            (mem_catClass.mp (mem_inter.mp hf).2).2.symm)
    _ = (univ.filter fun c => ∃ T, recOf c = some T ∧ A ∈ T).card := by
        rw [smul_eq_mul,Nat.mul_one]

/-- The colored crossing edges at `u` are at least as many as the colors
whose record has an entry at `u`: realization preserves the incidence. -/
theorem colored_at_ge [Fintype E] (h : ColorSystem G lab W D recOf cls) (u : V) :
    (univ.filter fun c => ∃ T, recOf c = some T ∧ ∃ j, Sum.inl (u,j) ∈ T).card ≤
      ((crossingAt G lab u).filter fun e => ∃ c, e ∈ cls c).card := by
  have ex : ∀ c ∈ univ.filter (fun c => ∃ T, recOf c = some T ∧ ∃ j, Sum.inl (u,j) ∈ T),
      ∃ e, e ∈ ((crossingAt G lab u).filter fun e => ∃ c, e ∈ cls c) ∧ e ∈ cls c := by
    intro c hc
    obtain ⟨_,T,hrec,j,hj⟩ := mem_filter.mp hc
    have real := h.realizes c T hrec
    rw [← real.image] at hj
    obtain ⟨e,he,hcat⟩ := mem_image.mp hj
    have inc := ((category_eq_inl_iff (real.cat e he)).mp hcat).1
    exact ⟨e,mem_filter.mpr ⟨mem_crossingAt.mpr ⟨inc,(real.cat e he).1⟩,c,he⟩,he⟩
  choose f hf using ex
  rw [← card_attach]
  apply card_le_card_of_injOn fun x => f x.1 x.2
  · intro x _
    exact mem_coe.mpr (hf x.1 x.2).1
  · intro x _ y _ eq0
    have eq : f x.1 x.2 = f y.1 y.2 := eq0
    by_contra ne
    have ne' : x.1 ≠ y.1 := fun e => ne (Subtype.ext e)
    have e1 := (hf x.1 x.2).2
    have e2 := (hf y.1 y.2).2
    rw [← eq] at e2
    exact disjoint_left.mp (h.disjoint x.1 y.1 ne') e1 e2

/-- An edge of a color whose record avoids `W` has both ends outside `W`. -/
theorem avoids_of_forest [Fintype L] (h : ColorSystem G lab W D recOf cls) {c : Fin D}
    {T : Finset (Cat V L)} (hrec : recOf c = some T) (hT : T ⊆ fCats V) {e : E}
    (he : e ∈ cls c) : (G.ends e).1 ∉ W ∧ (G.ends e).2 ∉ W := by
  obtain ⟨s,_,hs⟩ := mem_fCats.mp (hT ((h.realizes c T hrec).mem_record he))
  have av := category_eq_inr_iff.mp hs
  exact ⟨av.1,av.2.1⟩

end ColorSystem

end Overfull.V64.Crossings
