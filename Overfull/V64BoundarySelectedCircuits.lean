import Overfull.V64BoundarySelected
import Overfull.V64BoundaryCompletionSelectedCircuits
import Overfull.V64BoundaryCompletionParity

/-! Coloring the circuits with the selected colors in the proof of
Theorem 4.1 (TeX lines 2576–2623). "Take the decomposition of `H` together
with the separate circuits of the `s` reserve colors. Each circuit represents
a matching in `J⁺`, by compatibility of its forbidden parts. It contains at
most one edge of each auxiliary type … We first assign colors to the circuits
with auxiliary edges so that every selected color receives exactly one edge
of each auxiliary type. … Erase all auxiliary edges. Before erasure, each
selected color had even degree at every label; its auxiliary edges
contributed one incidence precisely at each odd label."

The result of this file is a coloring of the selected crossing copies with
the selected colors in which two copies in a common forbidden part have
different colors, together with, for each selected color, its set of
auxiliary edges: one of each type, with the same parity on every edge cut of
the labels as the copies of the color. -/

namespace Overfull.V64

open Finset ContractCircuit Forbidden ColorCircuits
open scoped Classical

/-- The elements of a sum of filtered multisets. -/
theorem mem_sum_filter {ι α : Type*} (s : Finset ι) (f : ι → Multiset α) (p : α → Prop)
    {d : DecidablePred p} {x : α} :
    x ∈ (s.val.map fun i => (f i).filter p).sum ↔ ∃ i ∈ s, x ∈ f i ∧ p x := by
  constructor
  · intro h
    obtain ⟨m,hm,xm⟩ := Multiset.mem_join.mp h
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hm
    exact ⟨i,hi,Multiset.mem_filter.mp xm⟩
  · rintro ⟨i,hi,xi,px⟩
    exact Multiset.mem_join.mpr
      ⟨_,Multiset.mem_map.mpr ⟨i,hi,rfl⟩,Multiset.mem_filter.mpr ⟨xi,px⟩⟩

/-- A sum of filtered parts of disjoint multisets without repetitions has no
repetitions. -/
theorem nodup_sum_filter {ι α : Type*} [Fintype ι] (s : Finset ι) (f : ι → Multiset α)
    (p : α → Prop) {d : DecidablePred p} (nodup : ∀ i, (f i).Nodup)
    (unique : ∀ i j x, x ∈ f i → x ∈ f j → i = j) :
    (s.val.map fun i => (f i).filter p).sum.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro x
  have cnt : Multiset.count x (s.val.map fun i => (f i).filter p).sum =
      ∑ i ∈ s, Multiset.count x ((f i).filter p) :=
    Multiset.count_sum' (s := s) (a := x) (f := fun i => (f i).filter p)
  rw [cnt]
  refine (sum_le_sum fun i _ =>
    Multiset.count_le_of_le x (Multiset.filter_le p (f i))).trans ?_
  refine (sum_le_sum_of_subset (subset_univ s)).trans ?_
  by_cases ex : ∃ i₀, x ∈ f i₀
  · obtain ⟨i₀,hi₀⟩ := ex
    rw [sum_eq_single i₀
      (fun i _ ne => Multiset.count_eq_zero_of_notMem fun hi => ne (unique i i₀ x hi hi₀))
      (fun no => (no (mem_univ _)).elim)]
    exact Multiset.nodup_iff_count_le_one.mp (nodup i₀) x
  · rw [sum_eq_zero fun i _ => Multiset.count_eq_zero_of_notMem fun hi => ex ⟨i,hi⟩]
    exact Nat.zero_le 1

/-- The set of the elements with a property does not depend on the way the
property is decided. -/
theorem filter_inst_eq {α : Type*} (s : Finset α) (p : α → Prop) {d d' : DecidablePred p} :
    @Finset.filter α p d s = @Finset.filter α p d' s := by
  have same : d = d' := Subsingleton.elim _ _
  rw [same]

namespace BoundaryData

variable {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E} {k : ℕ}
  {part : V → Option (Fin k)} {a : ℝ} {D : ℕ} {S : BoundaryData G part a D} {r : ℕ}
  {paths : List (Σ x y : G.CombinedLabel part a D, (Crossings.recordGraph S.T₀).Walk x y)}

local notation "𝒬" =>
  Multigraph.augmentedQuotient (crossingGraph S) (final S) (pairOf paths) D

/-- The selected colors on the selected crossing copies. -/
theorem Valid.selected_circuits (h : S.Valid r) (k5 : k ≤ 5)
    (isPath : ∀ P ∈ paths, P.2.2.IsPath ∧ P.1 ≠ P.2.1)
    (onePath : ∀ s, Sum.inr s ∈ S.T₀ → ∃! P, P ∈ paths ∧ s ∈ P.2.2.edges)
    (oddEnd : ∀ j, S.parity j = 1 → ∃! P, P ∈ paths ∧ (j = P.1 ∨ j = P.2.1))
    (ends : ∀ P ∈ paths, S.parity P.1 = 1 ∧ S.parity P.2.1 = 1)
    (dec : HasDecomposition 𝒬 (S.remainder paths).val) :
    ∃ (edgeColor : ↥(S.selected paths) → S.SelectedColor)
      (A : S.SelectedColor → Finset (↥S.crossing ⊕ PairType paths × Fin D)),
      (∀ (e f : ↥(S.selected paths))
        (p : Port (G.CombinedLabel part a D)
          (G.DetachedBoundaryVertex part a D ⊕ PairType paths × Bool)),
        Hits 𝒬 p e.val → Hits 𝒬 p f.val → edgeColor e = edgeColor f → e = f) ∧
      (∀ x e, e ∈ A x → ∃ t n, e = Sum.inr (t,n)) ∧
      (∀ x t, ∃! n, Sum.inr (t,n) ∈ A x) ∧
      ∀ x side, slack 𝒬 ((univ.filter fun e : ↥(S.selected paths) => edgeColor e = x).val.map
          Subtype.val) side (fun _ => false) % 2 =
        slack 𝒬 (A x).val side (fun _ => false) % 2 := by
  have distinct : ∀ P ∈ paths, P.1 ≠ P.2.1 := fun P hP => (isPath P hP).2
  obtain ⟨csH,sumH⟩ := dec
  -- the circuits of the reserve colors
  have reserveEx : ∀ xt : S.ReserveColor × PairType paths, ∃ C : Circuit 𝒬,
      ∀ e, e ∈ C.edges ↔ e = Sum.inr (xt.2,xt.1.val) ∨
        ∃ f : ↥S.crossing, e = Sum.inl f ∧ f.val ∈ S.cls xt.1.val ∧
          ∃ s ∈ xt.2.val.2.2.edges,
            Crossings.category (G.detachedBoundary part a D) S.final S.W f.val = Sum.inr s :=
    fun xt => h.reserve_circuit xt.1.property xt.2
      (isPath xt.2.val (List.mem_toFinset.mp xt.2.property)).1
      (isPath xt.2.val (List.mem_toFinset.mp xt.2.property)).2
  choose rc hrc using reserveEx
  -- the family: the decomposition of `H` and the circuits of the reserve colors
  obtain ⟨cs,csH',csR⟩ :
      ∃ cs : Fin csH.length ⊕ S.ReserveColor × PairType paths → Circuit 𝒬,
        (∀ i, cs (Sum.inl i) = csH.get i) ∧ ∀ xt, cs (Sum.inr xt) = rc xt :=
    ⟨Sum.elim (fun i => csH.get i) rc,fun _ => rfl,fun _ => rfl⟩
  have inH : ∀ (i : Fin csH.length) e, e ∈ (csH.get i).edges → e ∈ S.remainder paths := by
    intro i e he
    have mem : e ∈ (csH.map Circuit.edges).sum :=
      mem_list_sum.mpr ⟨_,List.mem_map_of_mem (List.get_mem csH i),he⟩
    rw [sumH] at mem
    exact mem
  have nodupH : (csH.map Circuit.edges).sum.Nodup := by
    rw [sumH]
    exact (S.remainder paths).nodup
  have remCover : ∀ e ∈ S.remainder paths, ∃ i : Fin csH.length, e ∈ (csH.get i).edges := by
    intro e he
    have mem : e ∈ (csH.map Circuit.edges).sum := by
      rw [sumH]
      exact he
    obtain ⟨m,hm,em⟩ := mem_list_sum.mp mem
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hm
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hC
    exact ⟨i,em⟩
  have reserveReal : ∀ (xt : S.ReserveColor × PairType paths) (f : ↥S.crossing),
      Sum.inl f ∈ (rc xt).edges → f.val ∈ S.cls xt.1.val ∧ ∃ s ∈ xt.2.val.2.2.edges,
        Crossings.category (G.detachedBoundary part a D) S.final S.W f.val = Sum.inr s := by
    intro xt f hf
    rcases (hrc xt _).mp hf with eq | ⟨f',eq,mem,rest⟩
    · exact (Sum.inl_ne_inr eq).elim
    · rw [← Sum.inl.inj eq] at mem rest
      exact ⟨mem,rest⟩
  have reserveAux : ∀ (xt : S.ReserveColor × PairType paths) (tn : PairType paths × Fin D),
      Sum.inr tn ∈ (rc xt).edges → tn = (xt.2,xt.1.val) := by
    intro xt tn hf
    rcases (hrc xt _).mp hf with eq | ⟨f',eq,_⟩
    · exact Sum.inr.inj eq
    · exact (Sum.inr_ne_inl eq).elim
  have inRecord : ∀ (x : Fin D), S.recOf x = some S.T₀ → ∀ (e : ↥(G.boundaryCopies part)),
      e ∈ S.cls x → ∀ s,
        Crossings.category (G.detachedBoundary part a D) S.final S.W e = Sum.inr s →
          Sum.inr s ∈ S.T₀ := by
    intro x hx e he s cat
    have real := h.coloring.system.realizes x S.T₀ hx
    have mem : Sum.inr s ∈
        Crossings.recordOf (G.detachedBoundary part a D) S.final S.W (S.cls x) := by
      unfold Crossings.recordOf
      exact mem_image_inst.mpr ⟨e,he,cat⟩
    rw [real.image] at mem
    exact mem
  -- the circuits are edge-disjoint
  have unique : ∀ i j e, e ∈ (cs i).edges → e ∈ (cs j).edges → i = j := by
    have mixed : ∀ (i : Fin csH.length) (xt : S.ReserveColor × PairType paths) e,
        e ∈ (csH.get i).edges → e ∈ (rc xt).edges → False := by
      intro i xt e hi hx
      have inRem := inH i e hi
      rcases e with f | tn
      · exact inl_mem_remainder.mp inRem xt.1.val (reserveReal xt f hx).1
      · have eq := reserveAux xt tn hx
        have blank := inr_mem_remainder.mp inRem
        rw [eq] at blank
        exact Option.some_ne_none _ (xt.1.property.symm.trans blank)
    intro i j e hi hj
    rcases i with i | xt <;> rcases j with j | xt'
    · rw [csH'] at hi hj
      exact congrArg Sum.inl (list_map_sum_nodup_index nodupH hi hj)
    · rw [csH'] at hi
      rw [csR] at hj
      exact (mixed i xt' e hi hj).elim
    · rw [csR] at hi
      rw [csH'] at hj
      exact (mixed j xt e hj hi).elim
    · rw [csR] at hi hj
      rcases e with f | tn
      · obtain ⟨m1,s1,hs1,c1⟩ := reserveReal xt f hi
        obtain ⟨m2,s2,hs2,c2⟩ := reserveReal xt' f hj
        have colour : xt.1 = xt'.1 := by
          by_contra ne
          have ne' : xt.1.val ≠ xt'.1.val := fun eq => ne (Subtype.ext eq)
          exact disjoint_left.mp (h.coloring.system.disjoint _ _ ne') m1 m2
        have ss : s2 = s1 := Sum.inr.inj (c2.symm.trans c1)
        rw [ss] at hs2
        obtain ⟨P,_,uniq⟩ := onePath s1 (inRecord _ xt.1.property _ m1 s1 c1)
        have p1 := uniq xt.2.val ⟨List.mem_toFinset.mp xt.2.property,hs1⟩
        have p2 := uniq xt'.2.val ⟨List.mem_toFinset.mp xt'.2.property,hs2⟩
        have types : xt.2 = xt'.2 := Subtype.ext (p1.trans p2.symm)
        exact congrArg Sum.inr (Prod.ext colour types)
      · have e1 := reserveAux xt tn hi
        have e2 := reserveAux xt' tn hj
        have eq : (xt.2,xt.1.val) = (xt'.2,xt'.1.val) := e1.symm.trans e2
        exact congrArg Sum.inr
          (Prod.ext (Subtype.ext (Prod.mk.inj eq).2) (Prod.mk.inj eq).1)
  -- they cover the selected crossing copies
  have cover : ∀ e ∈ S.selected paths, ∃ i, e ∈ (cs i).edges := by
    intro e he
    rcases e with f | tn
    · have sel := inl_mem_selected.mp he
      by_cases colored : ∃ x, f.val ∈ S.cls x
      · obtain ⟨x,hx⟩ := colored
        have res := sel x hx
        have cat := h.reserve_category res hx
        obtain ⟨P,⟨hP,onP⟩,_⟩ := onePath _ (inRecord x res _ hx _ cat)
        refine ⟨Sum.inr (⟨x,res⟩,⟨P,List.mem_toFinset.mpr hP⟩),?_⟩
        rw [csR]
        exact (hrc _ _).mpr (Or.inr ⟨f,rfl,hx,_,onP,cat⟩)
      · obtain ⟨i,hi⟩ := remCover _
          (inl_mem_remainder.mpr fun x hx => colored ⟨x,hx⟩)
        refine ⟨Sum.inl i,?_⟩
        rw [csH']
        exact hi
    · exact (inr_notMem_selected he).elim
  -- the auxiliary edges of each type with a selected color
  have auxEx : ∀ t : PairType paths, ∃ X : Finset (↥S.crossing ⊕ PairType paths × Fin D),
      ∀ e, e ∈ X ↔ ∃ n : Fin D, e = Sum.inr (t,n) ∧
        (S.recOf n = none ∨ S.recOf n = some S.T₀) :=
    fun t => exists_finset_mem_iff _
  choose aux memAux using auxEx
  have notReal : ∀ t, ∀ e ∈ aux t, e ∉ S.selected paths := by
    intro t e he sel
    obtain ⟨n,rfl,_⟩ := (memAux t e).mp he
    exact inr_notMem_selected sel
  have port : ∀ t, ∃ p, ∀ e ∈ aux t, Hits 𝒬 p e := by
    intro t
    refine ⟨((pairOf paths t).1,Sum.inr (t,false)),fun e he => ?_⟩
    obtain ⟨n,rfl,_⟩ := (memAux t e).mp he
    exact Or.inl rfl
  have on : ∀ t, ∀ e ∈ aux t, ∃ i, e ∈ (cs i).edges := by
    intro t e he
    obtain ⟨n,rfl,blank | res⟩ := (memAux t e).mp he
    · obtain ⟨i,hi⟩ := remCover _ ((inr_mem_remainder (tn := (t,n))).mpr blank)
      refine ⟨Sum.inl i,?_⟩
      rw [csH']
      exact hi
    · refine ⟨Sum.inr (⟨n,res⟩,t),?_⟩
      rw [csR]
      exact (hrc _ _).mpr (Or.inl rfl)
  have cardAux : ∀ t, (aux t).card = Fintype.card S.SelectedColor := by
    intro t
    have eq : aux t = (univ : Finset S.SelectedColor).map
        ⟨fun x => Sum.inr (t,x.val),
          fun x y eq => Subtype.ext (Prod.mk.inj (Sum.inr.inj eq)).2⟩ := by
      ext e
      rw [memAux,mem_map]
      constructor
      · rintro ⟨n,rfl,hn⟩
        exact ⟨⟨n,hn⟩,mem_univ _,rfl⟩
      · rintro ⟨x,_,rfl⟩
        exact ⟨x.val,rfl,x.property⟩
    rw [eq,card_map,card_univ]
  have allIn : ∀ i e, e ∈ (cs i).edges → e ∈ S.selected paths ∨ ∃ t, e ∈ aux t := by
    intro i e he
    rcases i with i | xt
    · rw [csH'] at he
      have inRem := inH i e he
      rcases e with f | tn
      · exact Or.inl (inl_mem_selected.mpr fun x hx =>
          (inl_mem_remainder.mp inRem x hx).elim)
      · exact Or.inr ⟨tn.1,(memAux _ _).mpr
          ⟨tn.2,rfl,Or.inl (inr_mem_remainder.mp inRem)⟩⟩
    · rw [csR] at he
      rcases e with f | tn
      · obtain ⟨m,_⟩ := reserveReal xt f he
        refine Or.inl (inl_mem_selected.mpr fun x hx => ?_)
        by_cases same : x = xt.1.val
        · rw [same]
          exact xt.1.property
        · exact (disjoint_left.mp (h.coloring.system.disjoint _ _ same) hx m).elim
      · have eq := reserveAux xt tn he
        refine Or.inr ⟨xt.2,(memAux _ _).mpr ⟨xt.1.val,?_,Or.inr xt.1.property⟩⟩
        rw [eq]
  have five := (G.card_combinedLabel_le part a D).trans k5
  have sixteen := h.sixteen
  have ten : 10 * S.restDegree < S.reserve r := by omega
  -- the colors of the circuits
  obtain ⟨paint,edgeColor,realizes,once⟩ :
      ∃ (paint : Fin csH.length ⊕ S.ReserveColor × PairType paths → S.SelectedColor)
        (edgeColor : ↥(S.selected paths) → S.SelectedColor),
        Realizes 𝒬 (S.selected paths) cs paint edgeColor ∧
        ∀ t x, ∃! i, (∃ e ∈ aux t, e ∈ (cs i).edges) ∧ paint i = x := by
    have types := card_types_le_two k5 distinct oddEnd ends
    have cases : Fintype.card (PairType paths) = 0 ∨ Fintype.card (PairType paths) = 1 ∨
        Fintype.card (PairType paths) = 2 := by omega
    rcases cases with c0 | c1 | c2
    · have empty : IsEmpty (PairType paths) := Fintype.card_eq_zero_iff.mp c0
      obtain ⟨paint,edgeColor,realizes⟩ := SelectedColors.color_circuits_none 𝒬 five cs unique
        (S.selected paths) cover S.restDegree (S.reserve r) h.selected_degree
        h.reserve_le_selected ten
      exact ⟨paint,edgeColor,realizes,fun t => (empty.false t).elim⟩
    · have univOne : (univ : Finset (PairType paths)).card = 1 := by
        rw [card_univ]
        exact c1
      obtain ⟨t₀,only⟩ := card_eq_one.mp univOne
      obtain ⟨paint,edgeColor,realizes,one⟩ := SelectedColors.color_circuits_one 𝒬 five cs
        unique (S.selected paths) (aux t₀) cover (port t₀) (on t₀) (cardAux t₀) S.restDegree
        (S.reserve r) h.selected_degree h.reserve_le_selected ten
      refine ⟨paint,edgeColor,realizes,fun t => ?_⟩
      have eq : t = t₀ := mem_singleton.mp (only ▸ mem_univ t)
      rw [eq]
      exact one
    · have univTwo : (univ : Finset (PairType paths)).card = 2 := by
        rw [card_univ]
        exact c2
      obtain ⟨t₁,t₂,ne,both⟩ := card_eq_two.mp univTwo
      have separate : S.reserve r ≤ (univ.filter fun i =>
          (∃ e ∈ aux t₁, e ∈ (cs i).edges) ∧ ¬ ∃ e ∈ aux t₂, e ∈ (cs i).edges).card := by
        rw [← h.card_reserve,← card_univ]
        apply card_le_card_of_injOn (fun x : S.ReserveColor =>
          (Sum.inr (x,t₁) : Fin csH.length ⊕ S.ReserveColor × PairType paths))
        · intro x _
          refine Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_univ _,
            ⟨Sum.inr (t₁,x.val),(memAux _ _).mpr ⟨x.val,rfl,Or.inr x.property⟩,?_⟩,?_⟩)
          · rw [csR]
            exact (hrc _ _).mpr (Or.inl rfl)
          · rintro ⟨e,he,one⟩
            obtain ⟨n,rfl,_⟩ := (memAux _ _).mp he
            rw [csR] at one
            exact ne (Prod.mk.inj (reserveAux _ _ one)).1.symm
        · intro x _ y _ eq
          exact (Prod.mk.inj (Sum.inr.inj eq)).1
      obtain ⟨paint,edgeColor,realizes,one₁,one₂⟩ := SelectedColors.color_circuits_two 𝒬 five
        cs unique (S.selected paths) (aux t₁) (aux t₂) cover (notReal t₁) (notReal t₂)
        (port t₁) (port t₂) (on t₁) (on t₂) (cardAux t₁) (cardAux t₂) S.restDegree
        (S.reserve r) h.selected_degree h.reserve_le_selected sixteen
        (separate.trans (le_of_eq (card_filter_inst _ _)))
      refine ⟨paint,edgeColor,realizes,fun t => ?_⟩
      have mem : t ∈ ({t₁,t₂} : Finset (PairType paths)) := both ▸ mem_univ t
      rcases mem_insert.mp mem with eq | eq
      · rw [eq]
        exact one₁
      · rw [mem_singleton.mp eq]
        exact one₂
  -- the auxiliary edges of a selected color
  have AEx : ∀ x : S.SelectedColor, ∃ X : Finset (↥S.crossing ⊕ PairType paths × Fin D),
      ∀ e, e ∈ X ↔ (∃ t, e ∈ aux t) ∧ ∃ i, paint i = x ∧ e ∈ (cs i).edges :=
    fun x => exists_finset_mem_iff _
  choose A memA using AEx
  refine ⟨edgeColor,A,realizes.2,?_,?_,?_⟩
  · intro x e he
    obtain ⟨⟨t,ht⟩,_⟩ := (memA x e).mp he
    obtain ⟨n,eq,_⟩ := (memAux t e).mp ht
    exact ⟨t,n,eq⟩
  · intro x t
    obtain ⟨i,⟨⟨e,he,ei⟩,pi⟩,uniq⟩ := once t x
    obtain ⟨n,rfl,hn⟩ := (memAux t e).mp he
    refine ⟨n,(memA x _).mpr ⟨⟨t,he⟩,i,pi,ei⟩,?_⟩
    intro n' hn'
    obtain ⟨⟨t',ht'⟩,i',pi',ei'⟩ := (memA x _).mp hn'
    obtain ⟨n'',eq,_⟩ := (memAux t' _).mp ht'
    have tt : t = t' := (Prod.mk.inj (Sum.inr.inj eq)).1
    rw [← tt] at ht'
    have ii : i' = i := uniq i' ⟨⟨_,ht',ei'⟩,pi'⟩
    rw [ii] at ei'
    obtain ⟨p,hp⟩ := port t
    have same := circuit_matching 𝒬 (cs i) p ei' ei (hp _ ht') (hp _ he)
    exact (Prod.mk.inj (Sum.inr.inj same)).2
  · intro x side
    have par := selectedColorParity _ _ _ _ _ 𝒬 cs (S.selected paths) paint edgeColor unique
      cover realizes x side
    have key : ∀ M : Multiset (↥S.crossing ⊕ PairType paths × Fin D), M = (A x).val →
        slack 𝒬 M side (fun _ => false) % 2 = slack 𝒬 (A x).val side (fun _ => false) % 2 := by
      rintro M rfl
      rfl
    refine (congrArg (fun F : Finset ↥(S.selected paths) =>
      slack 𝒬 (F.val.map Subtype.val) side (fun _ => false) % 2)
        (filter_inst_eq _ _)).trans (par.trans (key _ ?_))
    apply (Multiset.Nodup.ext ?_ (A x).nodup).mpr
    · intro e
      rw [mem_sum_filter]
      change _ ↔ e ∈ A x
      rw [memA]
      constructor
      · rintro ⟨i,hi,ei,notSel⟩
        exact ⟨(allIn i e ei).resolve_left notSel,i,(mem_filter_inst.mp hi).2,ei⟩
      · rintro ⟨⟨t,ht⟩,i,pi,ei⟩
        exact ⟨i,mem_filter_inst.mpr ⟨mem_univ _,pi⟩,ei,notReal t e ht⟩
    · exact nodup_sum_filter _ _ _ (fun i => (cs i).distinctEdges) unique

end BoundaryData

end Overfull.V64
