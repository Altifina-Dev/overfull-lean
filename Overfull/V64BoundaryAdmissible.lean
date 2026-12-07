import Overfull.V64BoundarySpecialSlack

/-! Admissibility of the uncolored remainder `H` of the augmented quotient
`Q` in the proof of Theorem 4.1 (TeX lines 2496–2520). A forbidden part that
does not come from `W` or an auxiliary vertex has at most `δΔ` incidences.
At least a `θ` fraction of every category and of every auxiliary type
remains, and all crossing edges inside `W` remain, so `H` keeps a `θ`
fraction of every edge cut. An edge cut with at most `3δΔ/θ` edges contains
no auxiliary type and no edge of a realized color. This gives admissibility
of `H`, and zero slack in `H` implies zero slack in `Q`. -/

namespace Overfull.V64

open Finset ContractCircuit Forbidden
open scoped Classical

namespace BoundaryData

variable {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E} {k : ℕ}
  {part : V → Option (Fin k)} {a : ℝ} {D : ℕ} (S : BoundaryData G part a D)
  (paths : List (Σ x y : G.CombinedLabel part a D, (Crossings.recordGraph S.T₀).Walk x y))

/-- The classes of edges of `Q` used for the retention of edge cuts: the
categories, the auxiliary types, and each crossing edge inside `W` alone. -/
noncomputable def cutClass (x : ↥S.crossing ⊕ PairType paths × Fin D) :
    Crossings.Cat (G.DetachedBoundaryVertex part a D) (G.CombinedLabel part a D) ⊕
      (PairType paths ⊕ ↥S.crossing) :=
  match x with
  | .inl f => if Crossings.Categorized (G.detachedBoundary part a D) S.final S.W f.val
      then .inl (Crossings.category (G.detachedBoundary part a D) S.final S.W f.val)
      else .inr (.inr f)
  | .inr tn => .inr (.inl tn.1)

variable {S} {paths} {r : ℕ}

theorem cutClass_cat {f : ↥S.crossing}
    (cat : Crossings.Categorized (G.detachedBoundary part a D) S.final S.W f.val) :
    S.cutClass paths (.inl f) =
      .inl (Crossings.category (G.detachedBoundary part a D) S.final S.W f.val) := by
  unfold cutClass
  exact ite_eq_left cat

theorem cutClass_inside {f : ↥S.crossing}
    (cat : ¬ Crossings.Categorized (G.detachedBoundary part a D) S.final S.W f.val) :
    S.cutClass paths (.inl f) = .inr (.inr f) := by
  unfold cutClass
  exact ite_eq_right cat

/-- A set of real edges of `Q` has at most as many elements as the copies of
`J*` with the property that describes it. -/
theorem card_real_le (P : ↥(G.boundaryCopies part) → Prop)
    (Z : Finset (↥S.crossing ⊕ PairType paths × Fin D))
    (hZ : ∀ x ∈ Z, ∃ f : ↥S.crossing, x = Sum.inl f ∧ P f.val) :
    Z.card ≤ (univ.filter P).card := by
  have first : Z ⊆ (univ.filter fun f : ↥S.crossing => P f.val).map
      ⟨Sum.inl,Sum.inl_injective⟩ := by
    intro x hx
    obtain ⟨f,rfl,hP⟩ := hZ x hx
    exact mem_map.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,hP⟩,rfl⟩
  have second : (univ.filter fun f : ↥S.crossing => P f.val).map
      ⟨Subtype.val,Subtype.val_injective⟩ ⊆ univ.filter P := by
    intro e he
    obtain ⟨f,hf,eq⟩ := mem_map.mp he
    have same : f.val = e := eq
    rw [← same]
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2⟩
  have c1 := card_le_card first
  have c2 := card_le_card second
  rw [card_map] at c1 c2
  exact c1.trans c2

/-- A set of real edges of `Q` described by a property of crossing copies. -/
theorem card_real_set (P : ↥(G.boundaryCopies part) → Prop)
    (cross : ∀ e, P e → Crossings.Crossing (G.detachedBoundary part a D) S.final e)
    (Z : Finset (↥S.crossing ⊕ PairType paths × Fin D))
    (hZ : ∀ x, x ∈ Z ↔ ∃ f : ↥S.crossing, x = Sum.inl f ∧ P f.val) :
    Z.card = (univ.filter P).card := by
  apply le_antisymm (card_real_le P Z fun x hx => (hZ x).mp hx)
  have image : (univ.filter P).card ≤ Z.card := by
    have sub : (univ.filter fun f : ↥S.crossing => P f.val).map
        ⟨Sum.inl,Sum.inl_injective⟩ ⊆ Z := by
      intro x hx
      obtain ⟨f,hf,eq⟩ := mem_map.mp hx
      exact (hZ x).mpr ⟨f,eq.symm,(mem_filter.mp hf).2⟩
    have onto : univ.filter P ⊆ (univ.filter fun f : ↥S.crossing => P f.val).map
        ⟨Subtype.val,Subtype.val_injective⟩ := by
      intro e he
      have hP := (mem_filter.mp he).2
      exact mem_map.mpr ⟨⟨e,mem_filter.mpr ⟨mem_univ _,cross e hP⟩⟩,
        mem_filter.mpr ⟨mem_univ _,hP⟩,rfl⟩
    have c1 := card_le_card sub
    have c2 := card_le_card onto
    rw [card_map] at c1 c2
    exact c2.trans c1
  exact image

/-- "Every other `Z` contains at most `δΔ` incidences of `Q`" (line 2496). -/
theorem Valid.other_small (h : S.Valid r)
    {p : Port (G.CombinedLabel part a D)
      (G.DetachedBoundaryVertex part a D ⊕ PairType paths × Bool)}
    (nsp : ¬ S.SpecialPort paths p) :
    ((univ.filter fun e : ↥S.crossing ⊕ PairType paths × Fin D =>
      portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p e = true).card :
        ℝ) ≤ Crossings.deltaOf S.β * D := by
  obtain ⟨x,px,hx⟩ : ∃ x, p.2 = Sum.inl x ∧ x ∉ S.W := by
    rcases hp : p.2 with x | tb
    · exact ⟨x,rfl,fun hx => nsp (Or.inl ⟨x,hx,hp⟩)⟩
    · exact (nsp (Or.inr ⟨tb,hp⟩)).elim
  have count := card_real_le (S := S) (paths := paths)
    (fun e => (G.detachedBoundary part a D).Incident x e ∧
      Crossings.Crossing (G.detachedBoundary part a D) S.final e)
    (univ.filter fun e : ↥S.crossing ⊕ PairType paths × Fin D =>
      portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p e = true)
    (fun y hy => by
      have through := (portMark_iff_through p y).mp (mem_filter.mp hy).2
      rcases y with f | ⟨t,n⟩
      · obtain ⟨x',px',inc⟩ := through_real through
        have same : x' = x := Sum.inl.inj (px'.symm.trans px)
        rw [same] at inc
        exact ⟨f,rfl,inc,(mem_filter.mp f.property).2⟩
      · obtain ⟨b,pb⟩ := through_aux through
        exact (Sum.inl_ne_inr (px.symm.trans pb)).elim)
  have degree : (univ.filter fun e : ↥(G.boundaryCopies part) =>
      (G.detachedBoundary part a D).Incident x e ∧
        Crossings.Crossing (G.detachedBoundary part a D) S.final e).card =
      Crossings.crossingDegree (G.detachedBoundary part a D) S.final x := by
    unfold Crossings.crossingDegree
    congr 1
    ext e
    rw [mem_filter,Crossings.mem_crossingAt]
    exact and_iff_right (mem_univ _)
  exact (Nat.cast_le.mpr (count.trans (le_of_eq ((card_filter_inst _ _).trans degree)))).trans
    (h.finalDegree x hx)

/-- A real edge of `Q` lies in the edge cut given by `side` exactly if its
copy of `J*` lies in the edge cut of the labels on the true side. -/
theorem crossing_real_iff (side : G.CombinedLabel part a D → Bool) (f : ↥S.crossing) :
    Crossing (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) side (.inl f) ↔
      Crossings.InCut (G.detachedBoundary part a D) S.final
        (univ.filter fun j => side j = true) f.val := by
  have key (j : G.CombinedLabel part a D) :
      j ∈ univ.filter (fun j => side j = true) ↔ side j = true := by
    rw [mem_filter]
    exact and_iff_right (mem_univ _)
  unfold Crossings.InCut
  rw [key,key]
  change side (S.final ((G.detachedBoundary part a D).ends f.val).1) ≠
    side (S.final ((G.detachedBoundary part a D).ends f.val).2) ↔ _
  exact not_congr Bool.eq_iff_iff

/-- "Each category and each auxiliary type lies wholly in an edge cut or is
disjoint from it, because its endpoint labels are fixed" (lines 2500–2501). -/
theorem cutClass_whole (side : G.CombinedLabel part a D → Bool)
    (e e' : ↥S.crossing ⊕ PairType paths × Fin D)
    (same : S.cutClass paths e = S.cutClass paths e')
    (c : Crossing (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) side e) :
    Crossing (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) side e' := by
  rcases e with f | ⟨t,n⟩ <;> rcases e' with f' | ⟨t',n'⟩
  · by_cases cat : Crossings.Categorized (G.detachedBoundary part a D) S.final S.W f.val
    · by_cases cat' : Crossings.Categorized (G.detachedBoundary part a D) S.final S.W f'.val
      · rw [cutClass_cat cat,cutClass_cat cat'] at same
        have eqc := Sum.inl.inj same
        rw [crossing_real_iff,Crossings.inCut_iff_category _ _ S.W,← eqc,
          ← Crossings.inCut_iff_category _ _ S.W,← crossing_real_iff]
        exact c
      · rw [cutClass_cat cat,cutClass_inside cat'] at same
        exact (Sum.inl_ne_inr same).elim
    · by_cases cat' : Crossings.Categorized (G.detachedBoundary part a D) S.final S.W f'.val
      · rw [cutClass_inside cat,cutClass_cat cat'] at same
        exact (Sum.inr_ne_inl same).elim
      · rw [cutClass_inside cat,cutClass_inside cat'] at same
        have ff : f = f' := Sum.inr.inj (Sum.inr.inj same)
        rw [← ff]
        exact c
  · by_cases cat : Crossings.Categorized (G.detachedBoundary part a D) S.final S.W f.val
    · rw [cutClass_cat cat] at same
      exact (Sum.inl_ne_inr same).elim
    · rw [cutClass_inside cat] at same
      exact (Sum.inr_ne_inl (Sum.inr.inj same)).elim
  · by_cases cat' : Crossings.Categorized (G.detachedBoundary part a D) S.final S.W f'.val
    · rw [cutClass_cat cat'] at same
      exact (Sum.inr_ne_inl same).elim
    · rw [cutClass_inside cat'] at same
      exact (Sum.inl_ne_inr (Sum.inr.inj same)).elim
  · have tt : t = t' := Sum.inl.inj (Sum.inr.inj same)
    rw [← tt]
    exact c

/-- A realized color class consists of copies with a category. -/
theorem Valid.colored_categorized (h : S.Valid r) {e : ↥(G.boundaryCopies part)} {c : Fin D}
    (he : e ∈ S.cls c) :
    Crossings.Categorized (G.detachedBoundary part a D) S.final S.W e := by
  rcases hrec : S.recOf c with _ | T
  · rw [h.coloring.system.blank c hrec] at he
    exact (notMem_empty _ he).elim
  · exact (h.coloring.system.realizes c T hrec).cat e he

/-- "At least a `θ` fraction of every original category remains, as do all
crossing edges inside `W`. Each auxiliary type has at least `θΔ` edges
left" (lines 2497–2499). -/
theorem Valid.class_retained (h : S.Valid r)
    (κ : Crossings.Cat (G.DetachedBoundaryVertex part a D) (G.CombinedLabel part a D) ⊕
      (PairType paths ⊕ ↥S.crossing)) :
    Crossings.thetaOf S.β *
        ((univ.filter fun e : ↥S.crossing ⊕ PairType paths × Fin D =>
          S.cutClass paths e = κ).card : ℝ) ≤
      (((S.remainder paths).filter fun e => S.cutClass paths e = κ).card : ℝ) := by
  have θpos := h.theta_pos
  have θle : Crossings.thetaOf S.β ≤ 1 := h.theta_le.trans (by norm_num)
  rcases κ with A | t | f₀
  · have all : (univ.filter fun e : ↥S.crossing ⊕ PairType paths × Fin D =>
        S.cutClass paths e = .inl A).card =
        (univ.filter fun e : ↥(G.boundaryCopies part) =>
          e ∈ Crossings.catClass (G.detachedBoundary part a D) S.final S.W A).card :=
      (card_real_set (S := S) (paths := paths)
        (fun e => e ∈ Crossings.catClass (G.detachedBoundary part a D) S.final S.W A)
        (fun e he => (Crossings.mem_catClass.mp he).1.1)
        (univ.filter fun e : ↥S.crossing ⊕ PairType paths × Fin D =>
          S.cutClass paths e = .inl A) (fun x => by
        rw [mem_filter]
        constructor
        · rintro ⟨_,eq⟩
          rcases x with f | tn
          · by_cases cat : Crossings.Categorized (G.detachedBoundary part a D) S.final S.W
                f.val
            · rw [cutClass_cat cat] at eq
              exact ⟨f,rfl,Crossings.mem_catClass.mpr ⟨cat,Sum.inl.inj eq⟩⟩
            · rw [cutClass_inside cat] at eq
              exact (Sum.inr_ne_inl eq).elim
          · exact (Sum.inr_ne_inl eq).elim
        · rintro ⟨f,rfl,mem⟩
          obtain ⟨cat,eq⟩ := Crossings.mem_catClass.mp mem
          refine ⟨mem_univ _,?_⟩
          rw [cutClass_cat cat,eq])).trans (card_filter_inst _ _)
    have rest : ((S.remainder paths).filter fun e => S.cutClass paths e = .inl A).card =
        (univ.filter fun e : ↥(G.boundaryCopies part) =>
          e ∈ Crossings.catClass (G.detachedBoundary part a D) S.final S.W A ∧
            ∀ c, e ∉ S.cls c).card :=
      (card_real_set (S := S) (paths := paths)
        (fun e => e ∈ Crossings.catClass (G.detachedBoundary part a D) S.final S.W A ∧
          ∀ c, e ∉ S.cls c)
        (fun e he => (Crossings.mem_catClass.mp he.1).1.1)
        ((S.remainder paths).filter fun e => S.cutClass paths e = .inl A) (fun x => by
        rw [mem_filter]
        constructor
        · rintro ⟨inR,eq⟩
          rcases x with f | tn
          · by_cases cat : Crossings.Categorized (G.detachedBoundary part a D) S.final S.W
                f.val
            · rw [cutClass_cat cat] at eq
              exact ⟨f,rfl,Crossings.mem_catClass.mpr ⟨cat,Sum.inl.inj eq⟩,
                inl_mem_remainder.mp inR⟩
            · rw [cutClass_inside cat] at eq
              exact (Sum.inr_ne_inl eq).elim
          · exact (Sum.inr_ne_inl eq).elim
        · rintro ⟨f,rfl,mem,free⟩
          obtain ⟨cat,eq⟩ := Crossings.mem_catClass.mp mem
          refine ⟨inl_mem_remainder.mpr free,?_⟩
          rw [cutClass_cat cat,eq])).trans (card_filter_inst _ _)
    have catAll : (univ.filter fun e : ↥(G.boundaryCopies part) =>
        e ∈ Crossings.catClass (G.detachedBoundary part a D) S.final S.W A) =
        Crossings.catClass (G.detachedBoundary part a D) S.final S.W A := by
      ext e
      rw [mem_filter]
      exact and_iff_right (mem_univ _)
    have catFree : (univ.filter fun e : ↥(G.boundaryCopies part) =>
        e ∈ Crossings.catClass (G.detachedBoundary part a D) S.final S.W A ∧
          ∀ c, e ∉ S.cls c) =
        (Crossings.catClass (G.detachedBoundary part a D) S.final S.W A).filter
          fun e => ¬ ∃ c, e ∈ S.cls c := by
      ext e
      rw [mem_filter,mem_filter]
      constructor
      · rintro ⟨_,mem,free⟩
        exact ⟨mem,fun ⟨c,hc⟩ => free c hc⟩
      · rintro ⟨mem,free⟩
        exact ⟨mem_univ _,mem,fun c hc => free ⟨c,hc⟩⟩
    have splitCard := card_filter_add_card_filter_not
      (s := Crossings.catClass (G.detachedBoundary part a D) S.final S.W A)
      (fun e => ∃ c, e ∈ S.cls c)
    have colored : (((Crossings.catClass (G.detachedBoundary part a D) S.final S.W A).filter
        fun e => ∃ c, e ∈ S.cls c).card : ℝ) ≤ (1 - Crossings.thetaOf S.β) *
        ((Crossings.catClass (G.detachedBoundary part a D) S.final S.W A).card : ℝ) :=
      le_of_eq_of_le (congrArg (fun n : ℕ => (n : ℝ)) (card_filter_inst _ _))
        (h.coloring.category A)
    rw [all,rest,catAll,catFree]
    have real : (((Crossings.catClass (G.detachedBoundary part a D) S.final S.W A).filter
        fun e => ∃ c, e ∈ S.cls c).card : ℝ) +
        (((Crossings.catClass (G.detachedBoundary part a D) S.final S.W A).filter
          fun e => ¬ ∃ c, e ∈ S.cls c).card : ℝ) =
        ((Crossings.catClass (G.detachedBoundary part a D) S.final S.W A).card : ℝ) := by
      exact_mod_cast splitCard
    linarith
  · have all : (univ.filter fun e : ↥S.crossing ⊕ PairType paths × Fin D =>
        S.cutClass paths e = .inr (.inl t)) =
        (univ : Finset (Fin D)).map
          ⟨fun n => Sum.inr (t,n),fun n n' eq => (Prod.mk.inj (Sum.inr.inj eq)).2⟩ := by
      ext x
      rw [mem_filter,mem_map]
      constructor
      · rintro ⟨_,eq⟩
        rcases x with f | ⟨t',n⟩
        · by_cases cat : Crossings.Categorized (G.detachedBoundary part a D) S.final S.W
              f.val
          · rw [cutClass_cat cat] at eq
            exact (Sum.inl_ne_inr eq).elim
          · rw [cutClass_inside cat] at eq
            exact (Sum.inr_ne_inl (Sum.inr.inj eq)).elim
        · have tt : t' = t := Sum.inl.inj (Sum.inr.inj eq)
          rw [tt]
          exact ⟨n,mem_univ _,rfl⟩
      · rintro ⟨n,_,eq⟩
        have same : Sum.inr (t,n) = x := eq
        rw [← same]
        exact ⟨mem_univ _,rfl⟩
    have rest : ((S.remainder paths).filter fun e => S.cutClass paths e = .inr (.inl t)) =
        (univ.filter fun n : Fin D => S.recOf n = none).map
          ⟨fun n => Sum.inr (t,n),fun n n' eq => (Prod.mk.inj (Sum.inr.inj eq)).2⟩ := by
      ext x
      rw [mem_filter,mem_map]
      constructor
      · rintro ⟨inR,eq⟩
        rcases x with f | ⟨t',n⟩
        · by_cases cat : Crossings.Categorized (G.detachedBoundary part a D) S.final S.W
              f.val
          · rw [cutClass_cat cat] at eq
            exact (Sum.inl_ne_inr eq).elim
          · rw [cutClass_inside cat] at eq
            exact (Sum.inr_ne_inl (Sum.inr.inj eq)).elim
        · have tt : t' = t := Sum.inl.inj (Sum.inr.inj eq)
          rw [tt]
          exact ⟨n,mem_filter.mpr ⟨mem_univ _,inr_mem_remainder.mp inR⟩,rfl⟩
      · rintro ⟨n,hn,eq⟩
        have same : Sum.inr (t,n) = x := eq
        rw [← same]
        exact ⟨inr_mem_remainder.mpr (mem_filter.mp hn).2,rfl⟩
    have blank : (univ.filter fun n : Fin D => ∃ T, S.recOf n = some T).card +
        (univ.filter fun n : Fin D => S.recOf n = none).card = D := by
      have splitCard := card_filter_add_card_filter_not (s := (univ : Finset (Fin D)))
        (fun n => ∃ T, S.recOf n = some T)
      rw [card_univ,Fintype.card_fin] at splitCard
      have same : (univ.filter fun n : Fin D => ¬ ∃ T, S.recOf n = some T) =
          univ.filter fun n : Fin D => S.recOf n = none := by
        apply filter_congr
        intro n _
        constructor
        · intro no
          rcases hrec : S.recOf n with _ | T
          · rfl
          · exact (no ⟨T,hrec⟩).elim
        · rintro none ⟨T,some⟩
          rw [none] at some
          exact Option.some_ne_none T some.symm
      rw [same] at splitCard
      exact splitCard
    have total : ((univ.filter fun n : Fin D => ∃ T, S.recOf n = some T).card : ℝ) ≤
        (1 - Crossings.thetaOf S.β) * D :=
      le_of_eq_of_le (congrArg (fun n : ℕ => (n : ℝ)) (card_filter_inst _ _)) h.coloring.total
    rw [all,rest,card_map,card_map,card_univ,Fintype.card_fin]
    have real : ((univ.filter fun n : Fin D => ∃ T, S.recOf n = some T).card : ℝ) +
        ((univ.filter fun n : Fin D => S.recOf n = none).card : ℝ) = (D : ℝ) := by
      exact_mod_cast blank
    linarith
  · have inside : ((S.remainder paths).filter fun e => S.cutClass paths e = .inr (.inr f₀)) =
        univ.filter fun e : ↥S.crossing ⊕ PairType paths × Fin D =>
          S.cutClass paths e = .inr (.inr f₀) := by
      ext x
      rw [mem_filter,mem_filter]
      constructor
      · rintro ⟨_,eq⟩
        exact ⟨mem_univ _,eq⟩
      · rintro ⟨_,eq⟩
        refine ⟨?_,eq⟩
        rcases x with f | tn
        · rw [inl_mem_remainder]
          intro c hc
          rw [cutClass_cat (h.colored_categorized hc)] at eq
          exact Sum.inl_ne_inr eq
        · exact (Sum.inl_ne_inr (Sum.inr.inj eq)).elim
    rw [inside]
    have nn : (0 : ℝ) ≤ ((univ.filter fun e : ↥S.crossing ⊕ PairType paths × Fin D =>
        S.cutClass paths e = .inr (.inr f₀)).card : ℝ) := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_right θle nn).trans (le_of_eq (one_mul _))

end BoundaryData

end Overfull.V64
