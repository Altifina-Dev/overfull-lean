import Overfull.PartitionScales
import Overfull.ExpansionWalks

/-! Fixed-length walks inside the actual induced cells of the double cover. -/

namespace Overfull.Partition

open DoubleCover Expansion
open Finset

variable {V : Type*}

private def side (W : Finset (V × Bool)) (b : Bool) : Finset W :=
  univ.filter fun x => x.val.2 = b

private theorem opp {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

private theorem side_mem (W : Finset (V × Bool)) (b : Bool) (x : W) :
    x ∈ side W b ↔ x.val.2 = b := by simp [side]

private theorem side_card [Fintype V] (W : Finset (V × Bool)) (b : Bool) :
    (side W b).card ≤ Fintype.card V := by
  let f (x : W) := x.val.1
  have inj : Set.InjOn f (↑(side W b) : Set W) := by
    intro x hx y hy h
    exact Subtype.ext (Prod.ext h (((side_mem W b x).mp hx).trans ((side_mem W b y).mp hy).symm))
  simpa using card_le_card_of_injOn f (t := (univ : Finset V)) (fun _ _ => mem_univ _) inj

section Cells

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
private theorem into_push (W : Finset (V × Bool)) (A : Finset W) (x : W) :
    into (cover G) (A.map (Function.Embedding.subtype _)) x.val =
      into ((cover G).induce (↑W : Set (V × Bool))) A x := by
  simp only [into, filter_map, card_map]
  rfl

omit [Fintype V] [DecidableEq V] in
private theorem between_push (W : Finset (V × Bool)) (A B : Finset W) :
    between (cover G) (A.map (Function.Embedding.subtype _)) (B.map (Function.Embedding.subtype _)) =
      between ((cover G).induce (↑W : Set (V × Bool))) A B := by
  simp [between, into_push]

omit [Fintype V] [DecidableEq V] in
private theorem all_push (W : Finset (V × Bool)) :
    (univ : Finset W).map (Function.Embedding.subtype _) = W := by
  ext v
  simp

omit [Fintype V] in
private theorem opposite_row (W : Finset (V × Bool)) (x : W) (U : Finset W) :
    into ((cover G).induce (↑W : Set (V × Bool))) (side W (!x.val.2) \ U) x =
      into ((cover G).induce (↑W : Set (V × Bool))) (univ \ U) x := by
  apply congrArg Finset.card
  ext y
  simp only [mem_filter, mem_sdiff, mem_univ, true_and]
  constructor
  · rintro ⟨⟨_,hu⟩,adj⟩
    exact ⟨hu,adj⟩
  · rintro ⟨hu,adj⟩
    exact ⟨⟨(side_mem W _ y).mpr (opp adj.2),hu⟩,adj⟩

omit [Fintype V] in
private theorem cell_cut (W : Finset (V × Bool)) (b : Bool) (U : Finset W) :
    cut ((cover G).induce (↑W : Set (V × Bool))) (side W b) (side W (!b)) U =
      between ((cover G).induce (↑W : Set (V × Bool))) U (univ \ U) := by
  let J := (cover G).induce (↑W : Set (V × Bool))
  let P := side W b
  let Q := side W (!b)
  have dis : Disjoint (P ∩ U) (Q ∩ U) := by
    apply disjoint_left.mpr
    intro x hx hy
    have p := (side_mem W b x).mp (mem_inter.mp hx).1
    have q := (side_mem W (!b) x).mp (mem_inter.mp hy).1
    cases b <;> simp_all
  have split : (P ∩ U) ∪ (Q ∩ U) = U := by
    ext x
    simp only [P,Q,mem_union,mem_inter,side_mem]
    cases x.val.2 <;> cases b <;> simp
  have rows (a : Bool) : between J (side W a ∩ U) (side W (!a) \ U) =
      between J (side W a ∩ U) (univ \ U) := by
    apply sum_congr rfl
    intro x hx
    have h := (side_mem W a x).mp (mem_inter.mp hx).1
    rw [← h, opposite_row]
  change between J (P ∩ U) (Q \ U) + between J (P \ U) (Q ∩ U) = between J U (univ \ U)
  rw [between_comm J (P \ U) (Q ∩ U), rows b]
  have other : between J (Q ∩ U) (P \ U) = between J (Q ∩ U) (univ \ U) := by
    simpa [Q,P] using rows (!b)
  rw [other]
  unfold between
  calc
    _ = ∑ v ∈ ((P ∩ U) ∪ (Q ∩ U)), (into J (univ \ U) v : ℝ) := (sum_union dis).symm
    _ = _ := by
      rw [split]
      apply sum_congr rfl
      intro z _
      apply congrArg Nat.cast
      apply congrArg Finset.card
      ext w
      simp

/-- Every balanced cut in the induced cell inherits the cover's bound,
and any prescribed opposite-sheet pair has the required walks inside it. -/
theorem surviving_cell_walks (W : Finset (V × Bool)) {m h t : ℝ}
    (size : (Fintype.card V : ℝ) = m) (hm : 0 < m) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hh : 0 ≤ h) (tiny : 8*h ≤ t*m) (mindeg : m/6 ≤ (G.maxDegree : ℝ)-h)
    (degrees : ∀ v ∈ W, (G.maxDegree : ℝ)-h ≤ (into (cover G) W v : ℝ))
    (cuts : balanced (cover G) W m (t*m^2/2)) (x y : W) (opposite : x.val.2 ≠ y.val.2) :
    scaleCoefficient t * m^(scaleLength t-1) ≤
      ((((cover G).induce (↑W : Set (V × Bool))).finsetWalkLength (scaleLength t) x y).card : ℝ) := by
  let J := (cover G).induce (↑W : Set (V × Bool))
  let b := x.val.2
  let P := side W b
  let Q := side W (!b)
  have sep : Disjoint P Q := by
    apply disjoint_left.mpr
    intro z h₁ h₂
    have e := ((side_mem W b z).mp h₁).symm.trans ((side_mem W (!b) z).mp h₂)
    cases b <;> simp_all
  have all : P ∪ Q = univ := by
    ext z
    simp only [P,Q,mem_union,side_mem,mem_univ,iff_true]
    cases z.val.2 <;> cases b <;> decide
  have row (z : W) : into J (side W (!z.val.2)) z = into (cover G) W z.val := by
    have hrow := opposite_row G W z ∅
    simp only [sdiff_empty] at hrow
    change into J _ z = into J univ z at hrow
    rw [hrow, ← into_push, all_push]
  have bounds (z : W) : (G.maxDegree : ℝ)-h ≤ (into J (side W (!z.val.2)) z : ℝ) ∧
      (into J (side W (!z.val.2)) z : ℝ) ≤ G.maxDegree := by
    rw [row]
    refine ⟨degrees _ z.property,?_⟩
    have inc : W.filter ((cover G).Adj z.val) ⊆ (cover G).neighborFinset z.val :=
      fun v hv => ((cover G).mem_neighborFinset _ _).mpr (mem_filter.mp hv).2
    have upper := card_le_card inc
    rw [SimpleGraph.card_neighborFinset_eq_degree, sheet_degree] at upper
    exact_mod_cast upper.trans (G.degree_le_maxDegree z.val.1)
  have large : LargeCuts J P Q m t := by
    intro U _ hu hc
    rw [all] at hc
    let e := Function.Embedding.subtype (fun p : V × Bool => p ∈ W)
    have rhs : W \ U.map e = (univ \ U).map e := by rw [map_sdiff, all_push]
    have sub : U.map e ⊆ W := by rintro _ hy; obtain ⟨v,_,rfl⟩ := mem_map.mp hy; exact v.property
    have old := cuts (U.map e) sub (by simpa using hu) (by simpa [rhs] using hc)
    rw [rhs,between_push] at old
    exact old.trans_eq (cell_cut G W b U).symm
  have psize (a : Bool) : ((side W a).card : ℝ) ≤ m :=
    (show ((side W a).card : ℝ) ≤ Fintype.card V by exact_mod_cast side_card W a).trans_eq size
  have dcap : (G.maxDegree : ℝ) ≤ m := (show (G.maxDegree : ℝ) ≤ Fintype.card V by
    exact_mod_cast G.maxDegree_le_of_forall_degree_le _ (fun v => (G.degree_lt_card_verts v).le)).trans_eq size
  have L := scaleLength_spec t
  have many := walks_of_surviving_cell J sep hm (by linarith : 0 < (G.maxDegree : ℝ)) ht ht₁ dcap hh tiny
    mindeg (psize b) (psize (!b))
    (fun z hz => by simpa [Q,(side_mem W b z).mp hz] using bounds z)
    (fun z hz => by simpa [P,(side_mem W (!b) z).mp hz] using bounds z) large L.2.1 L.2.2
    ((side_mem W b x).mpr rfl) ((side_mem W (!b) y).mpr (opp opposite))
  rw [show t*m/16 = (t/16)*m by ring, mul_pow] at many
  exact many

def CellWalkBounds (W : Finset (V × Bool)) (m t : ℝ) : Prop :=
  ∀ (x y : W), x.val.2 ≠ y.val.2 → scaleCoefficient t * m^(scaleLength t-1) ≤
    ((((cover G).induce (↑W : Set (V × Bool))).finsetWalkLength (scaleLength t) x y).card : ℝ)

open scoped Classical in
theorem ordinary_walks (W : Finset (V × Bool)) (fixed : flip ⁻¹' (W : Set (V × Bool)) = W)
    {m t : ℝ} (rich : CellWalkBounds G W m t)
    (u v : shore (↑W : Set (V × Bool)) false) :
    scaleCoefficient t * m^(scaleLength t-1) ≤
      (((G.induce (shore (↑W : Set (V × Bool)) false)).finsetWalkLength (scaleLength t) u v).card : ℝ) := by
  let A : Set (V × Bool) := W
  let J := (cover G).induce A
  let H := G.induce (shore A false)
  let L := scaleLength t
  let e := fixedCellIso G A fixed
  let x := e.symm (u,false)
  let y := e.symm (v,after L false)
  have oppSheet : x.val.2 ≠ y.val.2 := by
    change false ≠ after (scaleLength t) false
    obtain ⟨k,hk⟩ := (scaleLength_spec t).2.1
    rw [hk,after_odd]
    decide
  have eq : (J.finsetWalkLength L x y).card = (H.finsetWalkLength L u v).card := by
    rw [← J.card_set_walk_length_eq, ← H.card_set_walk_length_eq]
    exact Fintype.card_congr (ordinaryCellWalkEquiv G A fixed u v false L)
  exact (rich x y oppSheet).trans_eq (congrArg Nat.cast eq)

open scoped Classical in
theorem bipartite_walks (W : Finset (V × Bool)) (apart : Disjoint (W : Set (V × Bool)) (flip ⁻¹' W))
    {m t : ℝ} (rich : CellWalkBounds G W m t) (u : shore (↑W : Set (V × Bool)) false)
    (v : shore (↑W : Set (V × Bool)) true) :
    scaleCoefficient t * m^(scaleLength t-1) ≤
      (((crossingGraph G (shore (↑W : Set (V × Bool)) false) (shore (↑W : Set (V × Bool)) true)).finsetWalkLength
        (scaleLength t) ⟨u.val,Or.inl u.property⟩ ⟨v.val,Or.inr v.property⟩).card : ℝ) := by
  let A : Set (V × Bool) := W
  let J := (cover G).induce A
  let H := crossingGraph G (shore A false) (shore A true)
  let L := scaleLength t
  let x : W := ⟨(u.val,false),u.property⟩
  let y : W := ⟨(v.val,true),v.property⟩
  let eqv := exchangedCellIso G A apart
  have eq : (J.finsetWalkLength L x y).card = (H.finsetWalkLength L (eqv x) (eqv y)).card := by
    rw [← J.card_set_walk_length_eq, ← H.card_set_walk_length_eq]
    exact Fintype.card_congr (exchangedCellWalkEquiv G A apart x y L)
  exact (rich x y (by change false ≠ true; decide)).trans_eq (congrArg Nat.cast eq)

omit [Fintype V] [DecidableRel G.Adj] in
theorem fixed_or_apart {I : Type*} [DecidableEq I] (c : V × Bool → I)
    (D : Finset (V × Bool)) (stable : Refinement.Stable c sheetFlip)
    (invariant : ∀ v, sheetFlip v ∈ D ↔ v ∈ D) (i : I) [Fintype V] :
    let W : Set (V × Bool) := ↑(fiber c i \ D)
    flip ⁻¹' W = W ∨ Disjoint W (flip ⁻¹' W) := by
  intro W
  have mem (v : V × Bool) : v ∈ W ↔ c v = i ∧ v ∉ D := by simp [W,fiber]
  by_cases apart : Disjoint W (flip ⁻¹' W)
  · exact Or.inr apart
  obtain ⟨x,hx,hx'⟩ := Set.not_disjoint_iff.mp apart
  have eq := (mem x).mp hx
  have eq' := (mem (sheetFlip x)).mp hx'
  left
  ext v
  change sheetFlip v ∈ W ↔ v ∈ W
  rw [mem,mem,← invariant v]
  have equiv := stable v x
  rw [eq.1,eq'.1] at equiv
  tauto

end Cells

universe u

open scoped Classical in
/-- The graph-independent parameter list supplies simultaneous walk bounds
inside every surviving induced cell, using the original graph hypotheses. -/
theorem partition_with_walks (ε : ℝ → ℕ → ℝ)
    (pos : ∀ b L, 0 < b → b ≤ 1 → 3 ≤ L → Odd L → 0 < ε b L) :
    ∃ ζ > (0 : ℝ), ∃ T : Fin 20 → ℝ,
      (∀ i, 0 < T i ∧ T i < 1/1000000 ∧ 0 < scaleCoefficient (T i) ∧
        scaleCoefficient (T i) ≤ 1 ∧ 3 ≤ scaleLength (T i) ∧ Odd (scaleLength (T i)) ∧
        4/(T i)+5 ≤ (scaleLength (T i) : ℝ)) ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        let m : ℝ := Fintype.card V
        let d := G.maxDegree
        100 ≤ m → m ≤ 5*d+8 → (∑ v, (d-G.degree v) : ℕ) ≤ ζ*m^2 →
        ∃ (i : Fin 20) (h : ℝ) (I : Type) (eqI : DecidableEq I) (c : V × Bool → I)
          (D : Finset (V × Bool)), letI := eqI
          0 < h ∧ h < ε (scaleCoefficient (T i)) (scaleLength (T i))*m ∧
          8*h < T i*m ∧ m/6 < d-h ∧ Refinement.Stable c sheetFlip ∧ (D.card : ℝ) ≤ h/2 ∧
          (∀ v, sheetFlip v ∈ D ↔ v ∈ D) ∧
          (∀ v ∉ D, d-h ≤ (into (cover G) (fiber c (c v) \ D) v : ℝ)) ∧
          ∀ l, let W := fiber c l \ D
            CellWalkBounds G W m (T i) ∧
            (flip ⁻¹' (W : Set (V × Bool)) = W ∨ Disjoint (W : Set (V × Bool)) (flip ⁻¹' W)) := by
  classical
  obtain ⟨ζ,hζ,T,valid,build⟩ := cover_with_prescribed_tolerance.{u} ε pos
  refine ⟨ζ,hζ,T,valid,?_⟩
  intro V _ _ G _ m d order range deficiency
  obtain ⟨i,h,I,eqI,c,D,hpos,tolerance,tiny,mindeg,stable,deleted,flip,deg,cuts⟩ :=
    build V G order range deficiency
  let _ : DecidableEq I := eqI
  refine ⟨i,h,I,eqI,c,D,hpos,tolerance,tiny,mindeg,stable,deleted,flip,deg,?_⟩
  intro l W
  refine ⟨?_,fixed_or_apart c D stable flip l⟩
  apply surviving_cell_walks G W rfl (by linarith) (valid i).1 (by linarith [(valid i).2.1])
    hpos.le tiny.le mindeg.le _ (cuts l)
  intro v hv
  have eq : c v = l := (mem_filter.mp (mem_sdiff.mp hv).1).2
  simpa only [eq] using deg v (mem_sdiff.mp hv).2

end Overfull.Partition
