import Overfull.PartitionProjection
import Overfull.V64SheetPartition

/-! Project a fixed cell to an ordinary core, or two exchanged cells to a
bipartite core. Each cell represents exactly one of the counted parts. -/

namespace Overfull.V64.WeightedPartition

open Finset Overfull.Partition Overfull.DoubleCover Overfull.V64.WeightedRefinement
open scoped Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (G : Multigraph V E)

private theorem row_eq_shore (W : Finset (V × Bool)) (u : V) (b : Bool) :
    row (sheetWeight G) W (u,b) = ∑ v ∈ baseSide W (!b), G.multiplicity u v := by
  calc
    _ = ∑ z : V × Bool, if z ∈ W then sheetWeight G ((u,b),z) else 0 := by simp [row]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      cases b <;> simp [sheetWeight, baseSide, sum_filter]

private theorem row_le_shore (W : Finset (V × Bool)) {r : ℕ} (hr : 0 < r)
    (cap : G.MultiplicityLE r) (u : V) (b : Bool) :
    (row (sheetWeight G) W (u,b) : ℝ)/r ≤ (baseSide W (!b)).card := by
  rw [row_eq_shore]
  apply (div_le_iff₀ (by exact_mod_cast hr : (0:ℝ) < r)).mpr
  simpa using sum_le_sum (s := baseSide W (!b)) (fun v _ => (show (G.multiplicity u v : ℝ) ≤ r by
    exact_mod_cast cap u v))

private theorem shore_large (W : Finset (V × Bool)) (live : W.Nonempty) {k : ℝ} (kp : 0 < k)
    {r : ℕ} (hr : 0 < r) (cap : G.MultiplicityLE r)
    (degrees : ∀ x ∈ W, k ≤ (row (sheetWeight G) W x : ℝ)/r) (b : Bool) :
    k ≤ (baseSide W b).card := by
  have large (u : V) (c : Bool) (hc : (u,c) ∈ W) :
      k ≤ (baseSide W (!c)).card := (degrees _ hc).trans (row_le_shore G W hr cap u c)
  obtain ⟨⟨u,c⟩,hu⟩ := live
  by_cases eq : (!c) = b
  · simpa [eq] using large u c hu
  · have eq' : c = b := by cases b <;> cases c <;> simp_all
    have nonempty : (baseSide W (!c)).Nonempty := card_pos.mp
      (by exact_mod_cast (kp.trans_le (large u c hu)))
    obtain ⟨v,hv⟩ := nonempty
    have other := large v (!c) (mem_filter.mp hv).2
    simpa [eq'] using other

variable {J : SimpleGraph V} [DecidableRel J.Adj]

/-- Every odd walk in a fixed cell projects to a walk in its ordinary core,
with both endpoints prescribed, including equal endpoints. -/
private theorem fixed_walks (W : Finset (V × Bool)) (fixed : DoubleCover.flip ⁻¹' (W : Set (V × Bool)) = W)
    {B : ℝ} {L : ℕ} (odd : Odd L)
    (rich : ∀ x y : W, x.val.2 ≠ y.val.2 → B ≤
      (((cover J).induce (↑W : Set (V × Bool))).finsetWalkLength L x y).card)
    (u v : shore (↑W : Set (V × Bool)) false) :
    B ≤ ((J.induce (shore (↑W : Set (V × Bool)) false)).finsetWalkLength L u v).card := by
  let A : Set (V × Bool) := W
  let J' := (cover J).induce A
  let H := J.induce (shore A false)
  let e := fixedCellIso J A fixed
  let x := e.symm (u,false)
  let y := e.symm (v,after L false)
  have different : x.val.2 ≠ y.val.2 := by
    change false ≠ after L false
    obtain ⟨k,hk⟩ := odd
    rw [hk, after_odd]
    decide
  have eq : (J'.finsetWalkLength L x y).card = (H.finsetWalkLength L u v).card := by
    rw [← J'.card_set_walk_length_eq, ← H.card_set_walk_length_eq]
    exact Fintype.card_congr (ordinaryCellWalkEquiv J A fixed u v false L)
  exact (rich x y different).trans_eq (congrArg Nat.cast eq)

private theorem crossing_walks (W : Finset (V × Bool)) (apart : Disjoint (W : Set (V × Bool)) (DoubleCover.flip ⁻¹' W))
    {B : ℝ} {L : ℕ} (rich : ∀ x y : W, x.val.2 ≠ y.val.2 → B ≤
      (((cover J).induce (↑W : Set (V × Bool))).finsetWalkLength L x y).card)
    (u : shore (↑W : Set (V × Bool)) false) (v : shore (↑W : Set (V × Bool)) true) :
    B ≤ ((crossingGraph J (shore (↑W : Set (V × Bool)) false) (shore (↑W : Set (V × Bool)) true)).finsetWalkLength
      L ⟨u.val,Or.inl u.property⟩ ⟨v.val,Or.inr v.property⟩).card := by
  let A : Set (V × Bool) := W
  let J' := (cover J).induce A
  let H := crossingGraph J (shore A false) (shore A true)
  let x : W := ⟨(u.val,false),u.property⟩
  let y : W := ⟨(v.val,true),v.property⟩
  let e := exchangedCellIso J A apart
  have eq : (J'.finsetWalkLength L x y).card = (H.finsetWalkLength L (e x) (e y)).card := by
    rw [← J'.card_set_walk_length_eq, ← H.card_set_walk_length_eq]
    exact Fintype.card_congr (exchangedCellWalkEquiv J A apart x y L)
  exact (rich x y (by change false ≠ true; decide)).trans_eq (congrArg Nat.cast eq)

/-- Each listed cell represents its negative shore in the base partition.
A fixed cell represents an ordinary core. A pair exchanged by the sheet swap
represents the two disjoint parts of one bipartite core. -/
structure CorePartition {r Δ : ℕ} (hr : 0 < r) (cap : G.MultiplicityLE r)
    (s : WalkScale) (ξ : ℝ) where
  exceptional : Finset V
  parts : Finset (Finset (V × Bool))
  exceptional_size : (exceptional.card : ℝ) ≤ ξ * Fintype.card V
  covers : ∀ v, v ∉ exceptional ↔ ∃! W, W ∈ parts ∧ v ∈ baseSide W false
  outside : ∀ v ∈ exceptional, ∀ W ∈ parts, v ∉ baseSide W false
  exchange_closed : ∀ W ∈ parts, W.map exchange.toEmbedding ∈ parts
  shape : ∀ W ∈ parts, DoubleCover.flip ⁻¹' (W : Set (V × Bool)) = W ∨ Disjoint (W : Set (V × Bool)) (DoubleCover.flip ⁻¹' W)
  count : 1 ≤ parts.card ∧ parts.card ≤ 5
  count_four : (Fintype.card V : ℝ) ≤ 9*((Δ : ℝ)/r)/2 → parts.card ≤ 4
  size : ∀ W ∈ parts, ∀ b, (Δ : ℝ)/r - ξ*Fintype.card V ≤ (baseSide W b).card ∧
    (Fintype.card V : ℝ)/6 < (baseSide W b).card
  degree : ∀ W ∈ parts, ∀ b, ∀ u ∈ baseSide W b,
    (Δ : ℝ) - r*ξ*Fintype.card V ≤ ∑ v ∈ baseSide W (!b), (G.multiplicity u v : ℝ)
  ordinary : ∀ W ∈ parts, DoubleCover.flip ⁻¹' (W : Set (V × Bool)) = W → ∀ u v : shore (↑W : Set (V × Bool)) false,
    s.b*(Fintype.card V : ℝ)^(s.length-1) ≤ (((WeightedWalks.heavyGraph
      (WeightedWalks.bundleWeights G hr cap) s.rho_pos).induce (shore (↑W : Set (V × Bool)) false)).finsetWalkLength
        s.length u v).card
  bipartite : ∀ W ∈ parts, Disjoint (W : Set (V × Bool)) (DoubleCover.flip ⁻¹' W) → ∀
    (u : shore (↑W : Set (V × Bool)) false) (v : shore (↑W : Set (V × Bool)) true),
    s.b*(Fintype.card V : ℝ)^(s.length-1) ≤ ((crossingGraph
      (WeightedWalks.heavyGraph (WeightedWalks.bundleWeights G hr cap) s.rho_pos)
      (shore (↑W : Set (V × Bool)) false) (shore (↑W : Set (V × Bool)) true)).finsetWalkLength
        s.length ⟨u.val,Or.inl u.property⟩ ⟨v.val,Or.inr v.property⟩).card

universe u v

/-- Lemma 3.1 of v64, including its finite list, both order bounds on the
number of parts, the multigraph degree bound, and the heavy-pair walks. -/
theorem sparse_partition (ξ : ℝ → ℝ → ℕ → ℝ) {c : ℝ} (cp : 0 < c) (_c1 : c < 1)
    (pos : ∀ b ρ L, 0 < b → b ≤ 1 → 0 < ρ → ρ ≤ 1 → 3 ≤ L → Odd L → 0 < ξ b ρ L) :
    ∃ ε > (0:ℝ), ∃ scales : Fin 20 → WalkScale,
      ∀ (V : Type u) (E : Type v) [Fintype V] [DecidableEq V] [Fintype E]
        (G : Multigraph V E) (r Δ : ℕ) (hr : 0 < r) (_hp : 0 < Δ) (cap : G.MultiplicityLE r),
        let N : ℝ := Fintype.card V
        let d := (Δ : ℝ)/r
        0 < N → G.maxDegree ≤ Δ → Δ ≤ r*(Fintype.card V-1) → N ≤ (6-c)*d →
        (∑ v, ((Δ-G.degree v : ℕ) : ℝ)) ≤ ε*N*Δ →
        ∃ j, let s := scales j
          Nonempty (CorePartition G (Δ := Δ) hr cap s (ξ s.b s.ρ s.length)) := by
  classical
  obtain ⟨ε,εpos,scales,construct⟩ := sheet_partition.{u,v} ξ cp pos
  refine ⟨ε,εpos,scales,?_⟩
  intro V E _ _ _ G r Δ hr hp cap N d Np degree size order deficit
  obtain ⟨j,a,I,eqI,cells,D,ap,tol,ac,small,stable,del,swap,deg,walks⟩ :=
    construct V E G r Δ hr hp cap Np degree size order deficit
  let _ := eqI
  let s := scales j
  let h := ξ s.b s.ρ s.length
  let K (z : V × Bool) := fiber cells (cells z) \ D
  let C := (univ \ D).image K
  let U := baseSide D false
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  have dp : 0 < d := div_pos (by exact_mod_cast hp) rp
  have dN : N ≤ 6*d := by nlinarith only [order,mul_nonneg cp.le dp.le]
  have margin : N/6 < d-a*N := by
    have x := mul_lt_mul_of_pos_right ac Np
    have y := mul_le_mul_of_nonneg_left dN cp.le
    nlinarith only [x,y,order,mul_pos cp dp]
  have kp : 0 < d-a*N := lt_trans (by positivity) margin
  have relax : d-h*N ≤ d-a*N := by linarith only [mul_lt_mul_of_pos_right tol Np]
  have mk (z x : V × Bool) : x ∈ K z ↔ cells x = cells z ∧ x ∉ D := by simp [K,fiber]
  have member (W : Finset (V × Bool)) : W ∈ C ↔ ∃ z ∉ D, K z = W := by simp [C]
  have own (W : Finset (V × Bool)) (hw : W ∈ C) (x : V × Bool) (hx : x ∈ W) :
      K x = W ∧ x ∉ D := by
    obtain ⟨z,_,rfl⟩ := (member W).mp hw
    obtain ⟨eq,hn⟩ := (mk z x).mp hx
    exact ⟨by simp [K,eq],hn⟩
  have bounds (W : Finset (V × Bool)) (hw : W ∈ C) (x : V × Bool) (hx : x ∈ W) :
      d-a*N ≤ (row (sheetWeight G) W x : ℝ)/r := by
    obtain ⟨eq,hn⟩ := own W hw x hx
    exact eq ▸ deg x hn
  have big (W : Finset (V × Bool)) (hw : W ∈ C) (b : Bool) : d-a*N ≤ (baseSide W b).card := by
    apply shore_large G W _ kp hr cap (bounds W hw) b
    obtain ⟨z,hz,rfl⟩ := (member W).mp hw
    exact ⟨z,(mk z z).mpr ⟨rfl,hz⟩⟩
  have Ucard : (U.card : ℝ) ≤ a*N/2 := by
    have e : U.card ≤ D.card := card_le_card_of_injOn (fun v : V => (v,false))
      (fun v hv => (mem_filter.mp hv).2) (fun _ _ _ _ eq => congrArg Prod.fst eq)
    exact (show (U.card : ℝ) ≤ D.card by exact_mod_cast e).trans del
  have live : C.Nonempty := by
    have Uless : (U.card : ℝ) < N := by linarith only [Ucard,mul_lt_mul_of_pos_right small Np,Np]
    have bad : ¬ univ ⊆ U := by
      intro sub
      have all : Fintype.card V ≤ U.card := by simpa using card_le_card sub
      exact Uless.not_ge (show (Fintype.card V : ℝ) ≤ U.card by exact_mod_cast all)
    obtain ⟨v,_,hv⟩ := not_subset.mp bad
    exact ⟨K (v,false),(member _).mpr ⟨(v,false),fun hx => hv (mem_filter.mpr ⟨mem_univ _,hx⟩),rfl⟩⟩
  have dis : (↑C : Set (Finset (V × Bool))).PairwiseDisjoint (fun W => baseSide W false) := by
    intro A hA B hB ne
    apply disjoint_left.mpr
    intro v h₁ h₂
    exact ne ((own A hA _ (mem_filter.mp h₁).2).1.symm.trans (own B hB _ (mem_filter.mp h₂).2).1)
  have space : (∑ W ∈ C, ((baseSide W false).card : ℝ)) ≤ N := by
    have bound : (∑ W ∈ C, (baseSide W false).card) ≤ Fintype.card V := by
      rw [← card_biUnion dis]
      exact card_le_univ _
    change (∑ W ∈ C, ((baseSide W false).card : ℝ)) ≤ Fintype.card V
    exact_mod_cast bound
  have pack : (C.card : ℝ)*(d-a*N) ≤ N := by
    exact (by simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (s := C) (fun W hw => big W hw false) :
      (C.card : ℝ)*(d-a*N) ≤ ∑ W ∈ C, ((baseSide W false).card : ℝ)).trans space
  have outside (v : V) (hv : v ∈ U) (W : Finset (V × Bool)) (hw : W ∈ C) :
      v ∉ baseSide W false := fun hW => (own W hw (v,false) (mem_filter.mp hW).2).2 (mem_filter.mp hv).2
  refine ⟨j,⟨⟨U,C,?_,?_,outside,?_,?_,⟨card_pos.mpr live,?_⟩,?_,?_,?_,?_,?_⟩⟩⟩
  · change (U.card : ℝ) ≤ h*N
    linarith only [Ucard, mul_lt_mul_of_pos_right tol Np, mul_pos ap Np]
  · intro v
    constructor
    · intro hv
      have alive : (v,false) ∉ D := fun hd => hv (mem_filter.mpr ⟨mem_univ _,hd⟩)
      exact ⟨K (v,false),⟨(member _).mpr ⟨(v,false),alive,rfl⟩,
        mem_filter.mpr ⟨mem_univ _,(mk _ _).mpr ⟨rfl,alive⟩⟩⟩,
        fun W ⟨hw,hW⟩ => (own W hw (v,false) (mem_filter.mp hW).2).1.symm⟩
    · rintro ⟨W,⟨hw,hW⟩,_⟩ hv
      exact outside v hv W hw hW
  · intro W hw
    obtain ⟨z,hz,rfl⟩ := (member W).mp hw
    refine (member _).mpr ⟨exchange z, fun hx => hz ((swap z).mp hx),?_⟩
    ext y
    rw [mk]
    have eq : exchange (exchange y) = y := exchange.left_inv y
    have stable' := stable (exchange y) z
    rw [eq] at stable'
    constructor
    · rintro ⟨h,alive⟩
      exact mem_map.mpr ⟨exchange y,(mk _ _).mpr ⟨stable'.mpr h,fun d => alive ((swap y).mp d)⟩,eq⟩
    · rintro hy
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      obtain ⟨cx,alive⟩ := (mk _ _).mp hx
      exact ⟨(stable x z).mp cx,fun d => alive ((swap x).mp d)⟩
  · intro W hw
    obtain ⟨z,_,rfl⟩ := (member W).mp hw
    exact fixed_or_apart cells D stable swap (cells z)
  · by_contra! hC
    have six : (6:ℝ) ≤ C.card := by exact_mod_cast (by omega : 6 ≤ C.card)
    nlinarith only [pack,margin,mul_le_mul_of_nonneg_right six kp.le]
  · intro range
    change N ≤ 9*d/2 at range
    by_contra! hC
    have five : (5:ℝ) ≤ C.card := by exact_mod_cast (by omega : 5 ≤ C.card)
    nlinarith only [pack,range,mul_lt_mul_of_pos_right small Np,
      mul_le_mul_of_nonneg_right five kp.le,Np]
  · intro W hw b
    exact ⟨relax.trans (big W hw b),margin.trans_le (big W hw b)⟩
  · intro W hw b u hu
    have bound := (le_div_iff₀ rp).mp (relax.trans (bounds W hw (u,b) (mem_filter.mp hu).2))
    rw [row_eq_shore, Nat.cast_sum] at bound
    have degree : d*(r:ℝ) = Δ := div_mul_cancel₀ _ rp.ne'
    change (Δ:ℝ)-r*h*N ≤ _
    linarith only [show (d-h*N)*(r:ℝ) = Δ-r*h*N by rw [sub_mul,degree]; ring, bound]
  · intro W hw fixed
    obtain ⟨z,_,rfl⟩ := (member W).mp hw
    exact fixed_walks _ fixed s.acceptable.2.2.2.2.2 (walks (cells z))
  · intro W hw apart
    obtain ⟨z,_,rfl⟩ := (member W).mp hw
    exact crossing_walks _ apart (walks (cells z))

end Overfull.V64.WeightedPartition
