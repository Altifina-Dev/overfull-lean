import Overfull.V64BoundaryReserveCircuits
import Overfull.V64BoundaryColoringReturn
import Overfull.ColorCircuits

/-! The selected colors in the proof of Theorem 4.1 (TeX lines 2576–2579 and
2416–2429): "We will color its edges together with the reserve using the `s`
colors of `T₀` and the `t` blank colors. Call these the selected colors, and
keep every other color in place." The selected crossing copies, those that
are uncolored or have a reserve color, lie in a graph of maximum degree
`d ≤ 2θΔ`, and `16d < s`, `2d + 82aΔ < s` (4.4). There are at most two
auxiliary types: "the number of labels with `p_j = 1` is even, and there are
at most five labels". -/

namespace Overfull.V64

open Finset ContractCircuit Forbidden ColorCircuits
open scoped Classical

/-- The elements of a sum of a list of multisets. -/
theorem mem_list_sum {α : Type*} {l : List (Multiset α)} {x : α} :
    x ∈ l.sum ↔ ∃ m ∈ l, x ∈ m := by
  induction l with
  | nil => simp
  | cons m l ih =>
    rw [List.sum_cons,Multiset.mem_add,ih]
    constructor
    · rintro (h | ⟨m',hm',h⟩)
      · exact ⟨m,List.mem_cons_self,h⟩
      · exact ⟨m',List.mem_cons_of_mem _ hm',h⟩
    · rintro ⟨m',hm',h⟩
      rcases List.mem_cons.mp hm' with eq | tail
      · exact Or.inl (eq ▸ h)
      · exact Or.inr ⟨m',tail,h⟩

/-- If the sum of a list of multisets has no repeated element, every element
lies in the term of one index only. -/
theorem list_sum_nodup_index {α : Type*} {l : List (Multiset α)} (nodup : l.sum.Nodup) {x : α} :
    ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), x ∈ l[i] → x ∈ l[j] → i = j := by
  induction l with
  | nil =>
    intro i j hi
    exact (Nat.not_lt_zero i hi).elim
  | cons m l ih =>
    rw [List.sum_cons] at nodup
    have tail : l.sum.Nodup := Multiset.nodup_of_le (Multiset.le_add_left _ _) nodup
    have once : ∀ {i : ℕ} (hi : i < l.length), x ∈ m → x ∈ l[i] → False := by
      intro i hi xm xi
      have inSum : x ∈ l.sum := mem_list_sum.mpr ⟨l[i],List.getElem_mem hi,xi⟩
      have le := Multiset.nodup_iff_count_le_one.mp nodup x
      rw [Multiset.count_add] at le
      have c1 := Multiset.count_pos.mpr xm
      have c2 := Multiset.count_pos.mpr inSum
      omega
    intro i j hi hj xi xj
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => exact (once (Nat.lt_of_succ_lt_succ hj) xi xj).elim
    | succ i =>
      cases j with
      | zero => exact (once (Nat.lt_of_succ_lt_succ hi) xj xi).elim
      | succ j =>
        exact congrArg Nat.succ
          (ih tail (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) xi xj)

/-- The same for the images of the members of a list. -/
theorem list_map_sum_nodup_index {α β : Type*} {l : List β} {f : β → Multiset α}
    (nodup : (l.map f).sum.Nodup) {x : α} {i j : Fin l.length}
    (hi : x ∈ f (l.get i)) (hj : x ∈ f (l.get j)) : i = j := by
  have li : i.val < (l.map f).length := by
    rw [List.length_map]
    exact i.isLt
  have lj : j.val < (l.map f).length := by
    rw [List.length_map]
    exact j.isLt
  have xi : x ∈ (l.map f)[i.val] := by
    rw [List.getElem_map]
    exact hi
  have xj : x ∈ (l.map f)[j.val] := by
    rw [List.getElem_map]
    exact hj
  exact Fin.ext (list_sum_nodup_index nodup li lj xi xj)

namespace BoundaryData

variable {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E} {k : ℕ}
  {part : V → Option (Fin k)} {a : ℝ} {D : ℕ} (S : BoundaryData G part a D)
  (paths : List (Σ x y : G.CombinedLabel part a D, (Crossings.recordGraph S.T₀).Walk x y))

/-- The selected colors: the reserve colors and the blank colors. -/
abbrev SelectedColor : Type := {c : Fin D // S.recOf c = none ∨ S.recOf c = some S.T₀}

/-- The reserve colors: the colors assigned to `T₀`. -/
abbrev ReserveColor : Type := {c : Fin D // S.recOf c = some S.T₀}

/-- The selected crossing copies in the quotient `Q`: the uncolored crossing
copies and those of the reserve colors. -/
noncomputable def selected : Finset (↥S.crossing ⊕ PairType paths × Fin D) :=
  univ.filter fun x => Sum.elim
    (fun f : ↥S.crossing => ∀ c, f.val ∈ S.cls c → S.recOf c = some S.T₀) (fun _ => False) x

/-- The number `s` of reserve colors. -/
noncomputable def reserve (r : ℕ) : ℕ :=
  Crossings.reserveCount (G.detachedBoundary part a D) S.final S.W
    (Crossings.retained (G.detachedBoundary part a D) S.final S.W D r
      (Crossings.thetaOf S.β) (Crossings.deltaOf S.β) S.M) S.keep S.p D S.T₀

/-- The bound `d` of (4.4) on the degrees of the selected crossing copies. -/
noncomputable def restDegree : ℕ := ⌊2 * Crossings.thetaOf S.β * D⌋₊

variable {S} {paths} {r : ℕ}

theorem inl_mem_selected {f : ↥S.crossing} :
    (Sum.inl f) ∈ S.selected paths ↔ ∀ c, f.val ∈ S.cls c → S.recOf c = some S.T₀ := by
  unfold selected
  rw [mem_filter]
  exact and_iff_right (mem_univ _)

theorem inr_notMem_selected {tn : PairType paths × Fin D} :
    (Sum.inr tn) ∉ S.selected paths := by
  unfold selected
  rw [mem_filter]
  exact fun h => h.2

/-- There are `s` reserve colors. -/
theorem Valid.card_reserve (h : S.Valid r) : Fintype.card S.ReserveColor = S.reserve r := by
  rw [Fintype.card_subtype]
  have count := h.coloring.count S.T₀
  rw [Crossings.colorCount_self] at count
  exact (card_filter_inst _ _).trans count

/-- The selected colors include the `s` reserve colors. -/
theorem Valid.reserve_le_selected (h : S.Valid r) :
    S.reserve r ≤ Fintype.card S.SelectedColor := by
  rw [← h.card_reserve]
  exact Fintype.card_le_of_injective
    (fun x : S.ReserveColor => (⟨x.val,Or.inr x.property⟩ : S.SelectedColor))
    (fun x y eq => Subtype.ext (congrArg (fun z : S.SelectedColor => z.val) eq))

theorem Valid.restDegree_le (h : S.Valid r) :
    (S.restDegree : ℝ) ≤ 2 * Crossings.thetaOf S.β * D :=
  Nat.floor_le (mul_nonneg (mul_nonneg zero_le_two h.theta_pos.le) (Nat.cast_nonneg D))

/-- The second inequality of (4.4): `16d < s`. -/
theorem Valid.sixteen (h : S.Valid r) : 16 * S.restDegree < S.reserve r := by
  have le := h.restDegree_le
  have lt : 16 * (2 * Crossings.thetaOf S.β * D) < (S.reserve r : ℝ) := h.coloring.sixteen
  have real : ((16 * S.restDegree : ℕ) : ℝ) < (S.reserve r : ℝ) := by
    push_cast
    linarith
  exact_mod_cast real

/-- The third inequality of (4.4): `2d + 82aΔ < s`. -/
theorem Valid.room (h : S.Valid r) :
    2 * (S.restDegree : ℝ) + 82 * a * D < (S.reserve r : ℝ) := by
  have le := h.restDegree_le
  have lt : 2 * (2 * Crossings.thetaOf S.β * D) + 82 * a * D < (S.reserve r : ℝ) :=
    h.coloring.room
  linarith

/-- The first inequality of (4.4) at a vertex of `J*`. -/
theorem Valid.rest_card_le (h : S.Valid r) (w : G.DetachedBoundaryVertex part a D) :
    (Crossings.restAt (G.detachedBoundary part a D) S.final S.recOf S.cls S.T₀ w).card ≤
      S.restDegree :=
  Nat.le_floor (h.coloring.rest_le w)

/-- At most `d` selected crossing copies lie in each forbidden part of `Q`. -/
theorem Valid.selected_degree (h : S.Valid r)
    (p : Port (G.CombinedLabel part a D)
      (G.DetachedBoundaryVertex part a D ⊕ PairType paths × Bool)) :
    ((S.selected paths).filter
      (Hits (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p)).card ≤
        S.restDegree := by
  rcases p with ⟨j,w | tb⟩
  · have sub : (S.selected paths).filter
        (Hits (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) (j,Sum.inl w)) ⊆
        ((Crossings.restAt (G.detachedBoundary part a D) S.final S.recOf S.cls S.T₀ w).subtype
          (fun e => e ∈ S.crossing)).map ⟨Sum.inl,Sum.inl_injective⟩ := by
      intro e he
      obtain ⟨sel,hits⟩ := mem_filter.mp he
      rcases e with f | tn
      · refine mem_map.mpr ⟨f,mem_subtype.mpr ?_,rfl⟩
        unfold Crossings.restAt
        rw [mem_filter_inst,Crossings.mem_crossingAt]
        refine ⟨⟨?_,mem_crossing.mp f.property⟩,inl_mem_selected.mp sel⟩
        rcases hits with hl | hr
        · exact Or.inl (Sum.inl.inj (congrArg Prod.snd hl)).symm
        · exact Or.inr (Sum.inl.inj (congrArg Prod.snd hr)).symm
      · exact (inr_notMem_selected sel).elim
    refine (card_le_card sub).trans ?_
    rw [card_map,card_subtype]
    exact (card_filter_le _ _).trans (h.rest_card_le w)
  · have none : (S.selected paths).filter
        (Hits (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) (j,Sum.inr tb)) =
        ∅ := by
      rw [filter_eq_empty_iff]
      rintro (f | tn) sel hits
      · rcases hits with hl | hr
        · exact Sum.inl_ne_inr (congrArg Prod.snd hl)
        · exact Sum.inl_ne_inr (congrArg Prod.snd hr)
      · exact inr_notMem_selected sel
    rw [none,card_empty]
    exact Nat.zero_le _

/-- "There are at most two types: the number of labels with `p_j = 1` is
even, and there are at most five labels" (TeX lines 2440–2442). -/
theorem card_types_le_two (k5 : k ≤ 5) (distinct : ∀ P ∈ paths, P.1 ≠ P.2.1)
    (oddEnd : ∀ j, S.parity j = 1 → ∃! P, P ∈ paths ∧ (j = P.1 ∨ j = P.2.1))
    (ends : ∀ P ∈ paths, S.parity P.1 = 1 ∧ S.parity P.2.1 = 1) :
    Fintype.card (PairType paths) ≤ 2 := by
  have le := Fintype.card_le_of_injective _ (auxInj distinct oddEnd ends)
  rw [Fintype.card_prod,Fintype.card_bool] at le
  have five := (G.card_combinedLabel_le part a D).trans k5
  omega

/-- The auxiliary types with a vertex at the label `j`: one if `p_j = 1`,
none otherwise. -/
theorem card_types_meeting (hD : 0 < D) (distinct : ∀ P ∈ paths, P.1 ≠ P.2.1)
    (oddEnd : ∀ j, S.parity j = 1 → ∃! P, P ∈ paths ∧ (j = P.1 ∨ j = P.2.1))
    (ends : ∀ P ∈ paths, S.parity P.1 = 1 ∧ S.parity P.2.1 = 1)
    (j : G.CombinedLabel part a D) :
    (univ.filter fun t : PairType paths =>
      (pairOf paths t).1 = j ∨ (pairOf paths t).2 = j).card = S.parity j := by
  rw [← card_aux_meets distinct oddEnd ends ⟨0,hD⟩ j]
  have eq : (univ.filter fun tn : PairType paths × Fin D => tn.2 = ⟨0,hD⟩ ∧
      Meets (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) j (.inr tn)) =
      (univ.filter fun t : PairType paths =>
        (pairOf paths t).1 = j ∨ (pairOf paths t).2 = j).map
        ⟨fun t => (t,(⟨0,hD⟩ : Fin D)),fun t t' eq => (Prod.mk.inj eq).1⟩ := by
    ext ⟨t,n⟩
    rw [mem_filter,mem_map]
    constructor
    · rintro ⟨_,same,meets⟩
      have nn : n = ⟨0,hD⟩ := same
      refine ⟨t,mem_filter.mpr ⟨mem_univ _,meets⟩,?_⟩
      rw [nn]
      rfl
    · rintro ⟨t',ht',eq⟩
      have pair : (t',(⟨0,hD⟩ : Fin D)) = (t,n) := eq
      have tt : t' = t := (Prod.mk.inj pair).1
      have nn : (⟨0,hD⟩ : Fin D) = n := (Prod.mk.inj pair).2
      rw [← tt]
      exact ⟨mem_univ _,nn.symm,(mem_filter.mp ht').2⟩
  rw [eq,card_map]

end BoundaryData

end Overfull.V64
