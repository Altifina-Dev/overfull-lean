import Overfull.ColorCircuits
import Overfull.V64BoundaryCompletionHallMatching

/-! Assigning the selected colors to the circuits, in the completion of the
proof of Theorem 4.1 (TeX lines 2576–2623). The circuits are those of the
decomposition of `H` together with the separate circuits of the reserve
colors. The selected colors, the `s` reserve colors and the `t` blank colors,
form the type `C`.

The first part treats the circuits as pieces with footprints: the footprint
of a circuit is the set of vertices of `J*` covered by its matching after the
auxiliary edges are erased. Two pieces may receive the same color when their
footprints are disjoint (`ColorCircuits.ProperOn`). The second part applies
this to compatible circuits of a forbidden system. The greedy insertion of
the remaining circuits is `ColorCircuits.extend`, and the footprints of
circuits are those of `Overfull.ColorCircuits`. -/

namespace Overfull.V64

open Finset
open scoped Classical

namespace SelectedColors

open ColorCircuits

variable {T V C : Type*}

private theorem conflicts_le [Fintype T] (foot : T → Finset V) (vs : Finset V) (d : ℕ)
    (S : Finset T) (degree : ∀ v, (univ.filter fun i => v ∈ foot i).card ≤ d) :
    (S.filter fun i => ¬ Disjoint vs (foot i)).card ≤ vs.card * d := by
  have sub : (S.filter fun i => ¬ Disjoint vs (foot i)) ⊆
      vs.biUnion fun v => univ.filter fun i => v ∈ foot i := by
    intro i hi
    obtain ⟨v,hv⟩ := not_disjoint_iff_nonempty_inter.mp (mem_filter.mp hi).2
    obtain ⟨hv1,hv2⟩ := mem_inter.mp hv
    exact mem_biUnion.mpr ⟨v,hv1,mem_filter.mpr ⟨mem_univ _,hv2⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le_card_mul _ _ d fun v _ => degree v)

/-- **Pairing the two families with one auxiliary type** (TeX lines
2593–2609). "Dropping its one auxiliary edge leaves a matching in `J*` with
at most four edges, covering at most `2·4 = 8` vertices. At each such vertex,
the edge-disjoint circuits of the opposite family use distinct incident
crossing edges, so at most `d` of them meet that vertex. Summing over the
eight vertices bounds the conflicting members by `8d < g/2` … Form an
auxiliary bipartite graph `Q₁` whose vertices are the circuits in these two
families. Join two circuits when their represented matchings in `J*` are
disjoint. The minimum degree of `Q₁` is greater than `g/2`. … Thus Hall's
theorem pairs the two families into disjoint matchings." -/
theorem pair_families [Fintype T] (foot : T → Finset V) (d : ℕ)
    (degree : ∀ v, (univ.filter fun i => v ∈ foot i).card ≤ d) (Lf Rf : Finset T) (g : ℕ)
    (cardL : Lf.card = g) (cardR : Rf.card = g) (large : 16 * d < g)
    (smallL : ∀ i ∈ Lf, (foot i).card ≤ 8) (smallR : ∀ j ∈ Rf, (foot j).card ≤ 8) :
    ∃ π : Lf ≃ Rf, ∀ i : Lf, Disjoint (foot i.val) (foot (π i).val) := by
  obtain ⟨adj,hadj⟩ : ∃ adj : Lf → Rf → Prop,
      adj = fun i j => Disjoint (foot i.val) (foot j.val) := ⟨_,rfl⟩
  have adjIff (i : Lf) (j : Rf) : adj i j ↔ Disjoint (foot i.val) (foot j.val) := by
    rw [hadj]
  have degA : ∀ i : Lf, g < 2 * (univ.filter fun j : Rf => adj i j).card := by
    intro i
    have split := card_filter_add_card_filter_not (s := (univ : Finset Rf)) (fun j : Rf => adj i j)
    have bad : (univ.filter fun j : Rf => ¬ adj i j).card ≤ 8 * d := by
      have sub : (univ.filter fun j : Rf => ¬ adj i j).image Subtype.val ⊆
          Rf.filter fun j => ¬ Disjoint (foot i.val) (foot j) := by
        intro j hj
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
        exact mem_filter.mpr ⟨y.property,fun dis => (mem_filter.mp hy).2 ((adjIff i y).mpr dis)⟩
      have size := card_le_card sub
      rw [card_image_of_injective _ Subtype.val_injective] at size
      exact size.trans ((conflicts_le foot (foot i.val) d Rf degree).trans
        (Nat.mul_le_mul_right d (smallL i.val i.property)))
    rw [card_univ,Fintype.card_coe,cardR] at split
    omega
  have degB : ∀ j : Rf, g < 2 * (univ.filter fun i : Lf => adj i j).card := by
    intro j
    have split := card_filter_add_card_filter_not (s := (univ : Finset Lf)) (fun i : Lf => adj i j)
    have bad : (univ.filter fun i : Lf => ¬ adj i j).card ≤ 8 * d := by
      have sub : (univ.filter fun i : Lf => ¬ adj i j).image Subtype.val ⊆
          Lf.filter fun i => ¬ Disjoint (foot j.val) (foot i) := by
        intro i hi
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
        exact mem_filter.mpr ⟨y.property,
          fun dis => (mem_filter.mp hy).2 ((adjIff y j).mpr dis.symm)⟩
      have size := card_le_card sub
      rw [card_image_of_injective _ Subtype.val_injective] at size
      exact size.trans ((conflicts_le foot (foot j.val) d Lf degree).trans
        (Nat.mul_le_mul_right d (smallR j.val j.property)))
    rw [card_univ,Fintype.card_coe,cardL] at split
    omega
  obtain ⟨π,good⟩ := perfect_matching_of_minDegree adj g ((Fintype.card_coe Lf).trans cardL)
    ((Fintype.card_coe Rf).trans cardR) degA degB
  exact ⟨π,fun i => (adjIff i (π i)).mp (good i)⟩

/-- With no auxiliary type: "start with empty selected colors" and "insert
each remaining circuit entirely into one selected color" (TeX lines
2610–2621). -/
theorem assign_no_type [Fintype T] [Fintype C] (foot : T → Finset V) (d : ℕ)
    (degree : ∀ v, (univ.filter fun i => v ∈ foot i).card ≤ d)
    (small : ∀ i, (foot i).card ≤ 10) (room : 10 * d < Fintype.card C) :
    ∃ paint : T → C, ProperOn foot univ paint := by
  obtain ⟨c₀⟩ : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨paint,_,proper⟩ := extend foot ∅ (fun _ => c₀)
    (fun i hi => (notMem_empty i hi).elim) d degree
    (fun i _ => (Nat.mul_le_mul_right d (small i)).trans_lt room)
  exact ⟨paint,proper⟩

/-- With one auxiliary type: "give its `s+t` circuits distinct selected
colors" (TeX line 2588), then insert the remaining circuits. The set `first`
consists of the circuits with an edge of the type. Every color receives
exactly one of them. -/
theorem assign_one_type [Fintype T] [Fintype C] (foot : T → Finset V) (d : ℕ)
    (degree : ∀ v, (univ.filter fun i => v ∈ foot i).card ≤ d) (first : Finset T)
    (cardFirst : first.card = Fintype.card C)
    (smallRest : ∀ i, i ∉ first → (foot i).card ≤ 10) (room : 10 * d < Fintype.card C) :
    ∃ paint : T → C, ProperOn foot univ paint ∧ ∀ a, ∃! i, i ∈ first ∧ paint i = a := by
  obtain ⟨φ⟩ : Nonempty (first ≃ C) :=
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_coe]; exact cardFirst)⟩
  obtain ⟨c₀⟩ : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨base,hbase⟩ : ∃ base : T → C,
      base = fun i => if h : i ∈ first then φ ⟨i,h⟩ else c₀ := ⟨_,rfl⟩
  have onFirst (i : T) (h : i ∈ first) : base i = φ ⟨i,h⟩ := by
    simp only [hbase,dite_eq_left h]
  have proper : ProperOn foot first base := by
    intro i hi j hj ne same
    rw [onFirst i hi,onFirst j hj] at same
    exact (ne (congrArg Subtype.val (φ.injective same))).elim
  obtain ⟨paint,fixed,properAll⟩ := extend foot first base proper d degree
    (fun i hi => (Nat.mul_le_mul_right d (smallRest i hi)).trans_lt room)
  have paintFirst (i : T) (h : i ∈ first) : paint i = φ ⟨i,h⟩ :=
    (fixed i h).trans (onFirst i h)
  refine ⟨paint,properAll,fun a => ⟨(φ.symm a).val,⟨(φ.symm a).property,?_⟩,?_⟩⟩
  · rw [paintFirst _ (φ.symm a).property,Subtype.coe_eta,Equiv.apply_symm_apply]
  · rintro i ⟨iF,pa⟩
    rw [paintFirst i iF] at pa
    have eq : (⟨i,iF⟩ : first) = φ.symm a := by
      rw [← pa,Equiv.symm_apply_apply]
    exact congrArg Subtype.val eq

/-- With two auxiliary types (TeX lines 2589–2610): "With two types assign
distinct colors first to the circuits containing both. The families
containing only the first or only the second type have the same size `g`,
since each type has `s+t` selected edges. … Hall's theorem pairs the two
families into disjoint matchings. Assign the pairs the remaining selected
colors." The sets `first` and `second` consist of the circuits with an edge
of the first and of the second type. Every color receives exactly one
circuit of each of them. -/
theorem assign_two_types [Fintype T] [Fintype C] (foot : T → Finset V) (d : ℕ)
    (degree : ∀ v, (univ.filter fun i => v ∈ foot i).card ≤ d) (first second : Finset T)
    (cardFirst : first.card = Fintype.card C) (cardSecond : second.card = Fintype.card C)
    (large : 16 * d < (first \ second).card)
    (smallFirst : ∀ i ∈ first \ second, (foot i).card ≤ 8)
    (smallSecond : ∀ i ∈ second \ first, (foot i).card ≤ 8)
    (smallRest : ∀ i, i ∉ first → i ∉ second → (foot i).card ≤ 10)
    (room : 10 * d < Fintype.card C) :
    ∃ paint : T → C, ProperOn foot univ paint ∧ (∀ a, ∃! i, i ∈ first ∧ paint i = a) ∧
      ∀ a, ∃! i, i ∈ second ∧ paint i = a := by
  have sizes : (second \ first).card = (first \ second).card := by
    have h1 := card_sdiff_add_card_inter first second
    have h2 := card_sdiff_add_card_inter second first
    rw [inter_comm] at h2
    omega
  obtain ⟨π,disj⟩ := pair_families foot d degree (first \ second) (second \ first) _ rfl sizes
    large smallFirst smallSecond
  obtain ⟨φ⟩ : Nonempty (first ≃ C) :=
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_coe]; exact cardFirst)⟩
  obtain ⟨c₀⟩ : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨lift,hlift⟩ : ∃ lift : ↥(first \ second) → ↥first, ∀ y, (lift y).val = y.val :=
    ⟨fun y => ⟨y.val,(mem_sdiff.mp y.property).1⟩,fun _ => rfl⟩
  obtain ⟨base,hbase⟩ : ∃ base : T → C, base = fun i =>
      if h : i ∈ first then φ ⟨i,h⟩
      else if h' : i ∈ second \ first then φ (lift (π.symm ⟨i,h'⟩)) else c₀ := ⟨_,rfl⟩
  have onFirst (i : T) (h : i ∈ first) : base i = φ ⟨i,h⟩ := by
    simp only [hbase,dite_eq_left h]
  have onSecond (i : T) (h : i ∉ first) (h' : i ∈ second \ first) :
      base i = φ (lift (π.symm ⟨i,h'⟩)) := by
    simp only [hbase,dite_eq_right h,dite_eq_left h']
  have partner (j : T) (h' : j ∈ second \ first) :
      Disjoint (foot (π.symm ⟨j,h'⟩).val) (foot j) := by
    have h := disj (π.symm ⟨j,h'⟩)
    rw [Equiv.apply_symm_apply] at h
    exact h
  have proper : ProperOn foot (first ∪ second) base := by
    intro i hi j hj ne same
    by_cases iF : i ∈ first
    · by_cases jF : j ∈ first
      · rw [onFirst i iF,onFirst j jF] at same
        exact (ne (congrArg Subtype.val (φ.injective same))).elim
      · have jS : j ∈ second \ first :=
          mem_sdiff.mpr ⟨(mem_union.mp hj).resolve_left jF,jF⟩
        rw [onFirst i iF,onSecond j jF jS] at same
        have eq : i = (π.symm ⟨j,jS⟩).val :=
          (congrArg Subtype.val (φ.injective same)).trans (hlift _)
        rw [eq]
        exact partner j jS
    · have iS : i ∈ second \ first := mem_sdiff.mpr ⟨(mem_union.mp hi).resolve_left iF,iF⟩
      by_cases jF : j ∈ first
      · rw [onSecond i iF iS,onFirst j jF] at same
        have eq : j = (π.symm ⟨i,iS⟩).val :=
          (congrArg Subtype.val (φ.injective same.symm)).trans (hlift _)
        rw [eq]
        exact (partner i iS).symm
      · have jS : j ∈ second \ first :=
          mem_sdiff.mpr ⟨(mem_union.mp hj).resolve_left jF,jF⟩
        rw [onSecond i iF iS,onSecond j jF jS] at same
        have vals : (π.symm ⟨i,iS⟩).val = (π.symm ⟨j,jS⟩).val := by
          rw [← hlift,← hlift,φ.injective same]
        have eq : (⟨i,iS⟩ : ↥(second \ first)) = ⟨j,jS⟩ :=
          π.symm.injective (Subtype.ext vals)
        exact (ne (congrArg Subtype.val eq)).elim
  obtain ⟨paint,fixed,properAll⟩ := extend foot (first ∪ second) base proper d degree (by
    intro i hi
    have notF : i ∉ first := fun h => hi (mem_union_left _ h)
    have notS : i ∉ second := fun h => hi (mem_union_right _ h)
    exact (Nat.mul_le_mul_right d (smallRest i notF notS)).trans_lt room)
  have paintFirst (i : T) (h : i ∈ first) : paint i = φ ⟨i,h⟩ :=
    (fixed i (mem_union_left _ h)).trans (onFirst i h)
  have paintSecond (i : T) (h : i ∉ first) (h' : i ∈ second \ first) :
      paint i = φ (lift (π.symm ⟨i,h'⟩)) :=
    (fixed i (mem_union_right _ (mem_sdiff.mp h').1)).trans (onSecond i h h')
  have ofFirst (a : C) (i : T) (iF : i ∈ first) (pa : paint i = a) : i = (φ.symm a).val := by
    rw [paintFirst i iF] at pa
    have eq : (⟨i,iF⟩ : first) = φ.symm a := by
      rw [← pa,Equiv.symm_apply_apply]
    exact congrArg Subtype.val eq
  have ofSecond (a : C) (j : T) (jF : j ∉ first) (jS : j ∈ second \ first) (pa : paint j = a) :
      (π.symm ⟨j,jS⟩).val = (φ.symm a).val := by
    rw [paintSecond j jF jS] at pa
    have eq : lift (π.symm ⟨j,jS⟩) = φ.symm a := by
      rw [← pa,Equiv.symm_apply_apply]
    rw [← hlift,eq]
  refine ⟨paint,properAll,fun a => ⟨(φ.symm a).val,⟨(φ.symm a).property,?_⟩,?_⟩,fun a => ?_⟩
  · rw [paintFirst _ (φ.symm a).property,Subtype.coe_eta,Equiv.apply_symm_apply]
  · rintro i ⟨iF,pa⟩
    exact ofFirst a i iF pa
  · by_cases hl : (φ.symm a).val ∈ second
    · refine ⟨(φ.symm a).val,⟨hl,?_⟩,?_⟩
      · rw [paintFirst _ (φ.symm a).property,Subtype.coe_eta,Equiv.apply_symm_apply]
      · rintro j ⟨jS,pa⟩
        by_cases jF : j ∈ first
        · exact ofFirst a j jF pa
        · exfalso
          have jS' : j ∈ second \ first := mem_sdiff.mpr ⟨jS,jF⟩
          have val := ofSecond a j jF jS' pa
          have out := (mem_sdiff.mp (π.symm ⟨j,jS'⟩).property).2
          rw [val] at out
          exact out hl
    · have hL : (φ.symm a).val ∈ first \ second := mem_sdiff.mpr ⟨(φ.symm a).property,hl⟩
      obtain ⟨y₀,hy₀⟩ : ∃ y₀ : ↥(first \ second), y₀ = ⟨(φ.symm a).val,hL⟩ := ⟨_,rfl⟩
      have y₀val : y₀.val = (φ.symm a).val := by
        rw [hy₀]
      have jF : (π y₀).val ∉ first := (mem_sdiff.mp (π y₀).property).2
      refine ⟨(π y₀).val,⟨(mem_sdiff.mp (π y₀).property).1,?_⟩,?_⟩
      · rw [paintSecond _ jF (π y₀).property,Subtype.coe_eta,Equiv.symm_apply_apply]
        have eq : lift y₀ = φ.symm a := Subtype.ext ((hlift y₀).trans y₀val)
        rw [eq,Equiv.apply_symm_apply]
      · rintro j ⟨jS,pa⟩
        by_cases jF' : j ∈ first
        · exfalso
          have eq := ofFirst a j jF' pa
          rw [eq] at jS
          exact hl jS
        · have jS' : j ∈ second \ first := mem_sdiff.mpr ⟨jS,jF'⟩
          have val := ofSecond a j jF' jS' pa
          have back : π.symm ⟨j,jS'⟩ = y₀ := Subtype.ext (val.trans y₀val.symm)
          have eq : (⟨j,jS'⟩ : ↥(second \ first)) = π y₀ := by
            rw [← back,Equiv.apply_symm_apply]
          exact congrArg Subtype.val eq

end SelectedColors

end Overfull.V64
