import Overfull.V64CoreBounds
import Overfull.V64CoresOfPartition
import Overfull.V64FiveTightStatement
import Overfull.V64ApplicationsCriticalDensity

/-! Theorem 6.1 from Theorem 4.1. The partition of Lemma 3.1 is passed to
the boundary theorem. Its tight-set alternative gives the five tight odd
sets. Its coloring alternative extends to a coloring of the whole graph by
Lemma 2.1 and Theorem 5.1. -/

namespace Overfull.V64

open Finset
open scoped Classical

/-- The second alternative of Theorem 4.1 gives five disjoint nontrivial
tight odd sets that omit exactly the five special vertices. -/
theorem fiveTight_of_shores {V E : Type} [Fintype V] [Fintype E] (G : Multigraph V E) {D : ℕ}
    {part : V → Option (Fin 5)} (shores : G.FiveShoreStructure D part)
    (big : ∀ i, 5 ≤ (univ.filter fun v => part v = some i).card) :
    ∃ X : Fin 5 → Finset V, G.TightFamily D X ∧ ((univ : Finset V) \ univ.biUnion X).card = 5 := by
  obtain ⟨_,T,w,uniq,evenT,coreT,wT,tight,_,_⟩ := shores
  have sub (i : Fin 5) : (univ.filter fun v => part v = some i) ⊆ T i := by
    intro v hv
    exact ((coreT i v).mpr (mem_filter.mp hv).2).1
  have cardT (i : Fin 5) : 5 ≤ (T i).card := (big i).trans (card_le_card (sub i))
  have same (v : V) (i j : Fin 5) (hi : v ∈ T i) (hj : v ∈ T j) : i = j := by
    obtain ⟨l,_,only⟩ := uniq v
    exact (only i hi).trans (only j hj).symm
  have cardX (i : Fin 5) : ((T i).erase (w i)).card = (T i).card - 1 := card_erase_of_mem (wT i)
  refine ⟨fun i => (T i).erase (w i),⟨?_,?_⟩,?_⟩
  · intro i
    have five := cardT i
    obtain ⟨t,ht⟩ := evenT i
    refine ⟨by rw [cardX]; omega,⟨t-1,by rw [cardX]; omega⟩,?_⟩
    rw [tight i,cardX]
    congr 1
  · intro i j ne
    rw [disjoint_left]
    intro v hi hj
    exact ne (same v i j (mem_erase.mp hi).2 (mem_erase.mp hj).2)
  · have eq : (univ : Finset V) \ univ.biUnion (fun i => (T i).erase (w i)) = univ.image w := by
      ext v
      rw [mem_sdiff,mem_image]
      constructor
      · rintro ⟨_,out⟩
        obtain ⟨i,hi,_⟩ := uniq v
        refine ⟨i,mem_univ _,?_⟩
        by_contra ne
        exact out (mem_biUnion.mpr ⟨i,mem_univ _,mem_erase.mpr ⟨fun h => ne h.symm,hi⟩⟩)
      · rintro ⟨i,_,rfl⟩
        refine ⟨mem_univ _,fun inside => ?_⟩
        obtain ⟨j,_,hj⟩ := mem_biUnion.mp inside
        obtain ⟨ne,mem⟩ := mem_erase.mp hj
        have ij := same (w i) i j (wT i) mem
        exact ne (congrArg w ij)
    have inj : Function.Injective w := by
      intro i j h
      exact same (w i) i j (wT i) (h ▸ wT j)
    rw [eq,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

namespace CoreSystem

variable {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E} {D r k L : ℕ} {ξ b ρ : ℝ}
  (sys : CoreSystem G D r ξ b ρ L k)

/-- Every core has more than a sixth of the vertices. -/
theorem core_card_gt (i : Fin k) :
    (Fintype.card V : ℝ)/6 < (univ.filter fun v => sys.part v = some i).card := by
  have h := (sys.size i true (Or.inr rfl)).2
  have sub : (univ.filter fun v => sys.part v = some i ∧ sys.side v = true).card ≤
      (univ.filter fun v => sys.part v = some i).card :=
    card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.1⟩
  exact h.trans_le (by exact_mod_cast sub)

/-- In a graph of order at least 100 every core has at least sixteen vertices. -/
theorem core_card_ge (N100 : 100 ≤ Fintype.card V) (i : Fin k) :
    16 ≤ (univ.filter fun v => sys.part v = some i).card := by
  have h := sys.core_card_gt i
  have n : (100:ℝ) ≤ Fintype.card V := by exact_mod_cast N100
  by_contra lt
  have small : ((univ.filter fun v => sys.part v = some i).card : ℝ) ≤ 15 := by
    exact_mod_cast (by omega : (univ.filter fun v => sys.part v = some i).card ≤ 15)
  linarith

include sys in
/-- The exceptional set is not everything: there is at least one core. -/
theorem one_le_count (N0 : 0 < Fintype.card V) (ξ1 : ξ < 1) : 1 ≤ k := by
  by_contra h
  have k0 : k = 0 := by omega
  subst k0
  have all : (univ.filter fun v => sys.part v = none) = univ := by
    ext v
    simp only [mem_filter,mem_univ,true_and,iff_true]
    cases pv : sys.part v with
    | none => rfl
    | some i => exact i.elim0
  have exc := sys.exceptional_size
  rw [all,card_univ] at exc
  have NposR : (0:ℝ) < Fintype.card V := by exact_mod_cast N0
  have lt := mul_lt_mul_of_pos_right ξ1 NposR
  linarith

/-- The three numerical hypotheses of Theorem 4.1 for a partition into cores. -/
theorem boundary_bounds (reg : G.Regular D) (hr : 0 < r) (hD : 0 < D) {a : ℝ} (ξ0 : 0 < ξ)
    (ξa : ξ ≤ a/42) (rN6 : (r:ℝ) * Fintype.card V ≤ 6 * D) :
    (r : ℝ) * (univ.filter fun v => sys.part v = none).card ≤ a * D ∧
    (∀ v, sys.part v ≠ none → ((G.boundaryGraph sys.part).degree v : ℝ) ≤ a * D) ∧
    (r : ℝ) * (G.boundaryCopies sys.part).card ≤ a * (D : ℝ)^2 := by
  have rpos : (0:ℝ) < r := by exact_mod_cast hr
  have Dpos : (0:ℝ) < D := by exact_mod_cast hD
  have a0 : 0 < a := by linarith
  have excR : ((univ.filter fun v => sys.part v = none).card : ℝ) ≤ ξ * Fintype.card V :=
    sys.exceptional_size
  have rξN : (r:ℝ) * ξ * Fintype.card V ≤ 6 * ξ * D := by
    have h := mul_le_mul_of_nonneg_left rN6 ξ0.le
    linarith
  have sixξ : 6 * ξ * (D:ℝ) ≤ a * D := by
    have h := mul_le_mul_of_nonneg_right ξa Dpos.le
    have ad : 0 ≤ a * (D:ℝ) := mul_nonneg a0.le Dpos.le
    linarith
  have rU : (r:ℝ) * (univ.filter fun v => sys.part v = none).card ≤ 6 * ξ * D := by
    have s1 := mul_le_mul_of_nonneg_left excR rpos.le
    linarith
  refine ⟨rU.trans sixξ,?_,?_⟩
  · intro v hv
    obtain ⟨i,pv⟩ := Option.ne_none_iff_exists'.mp hv
    have le : (G.boundaryGraph sys.part).degree v ≤
        ((sys.toCoreLabels.outerCopies G).filter (G.Incident v)).card := by
      rw [G.degree_onEdges]
      exact card_le_card (filter_subset_filter _ (sys.toCoreLabels.boundary_subset_outer G))
    have cast : ((G.boundaryGraph sys.part).degree v : ℝ) ≤
        ((sys.toCoreLabels.outerCopies G).filter (G.Incident v)).card := by exact_mod_cast le
    exact cast.trans ((sys.outerDegree_le reg pv).trans (rξN.trans sixξ))
  · have outerCard := sys.outer_card_le reg ξ0.le
    have t1 : (r:ℝ) * ((univ.filter fun v => sys.part v = none).card * D) ≤ 6 * ξ * D * D := by
      have h := mul_le_mul_of_nonneg_right rU Dpos.le
      linarith
    have t2 : (r:ℝ) * Fintype.card V * (r * ξ * Fintype.card V) ≤ 6 * D * (6 * ξ * D) :=
      mul_le_mul rN6 rξN
        (mul_nonneg (mul_nonneg rpos.le ξ0.le) (Nat.cast_nonneg _)) (mul_nonneg (by norm_num) Dpos.le)
    have t3 := mul_le_mul_of_nonneg_left outerCard rpos.le
    have rOuter : (r:ℝ) * (sys.toCoreLabels.outerCopies G).card ≤ 21 * ξ * (D:ℝ)^2 := by
      linarith
    have sub : ((G.boundaryCopies sys.part).card : ℝ) ≤ (sys.toCoreLabels.outerCopies G).card := by
      exact_mod_cast card_le_card (sys.toCoreLabels.boundary_subset_outer G)
    have s := mul_le_mul_of_nonneg_left sub rpos.le
    have half : 21 * ξ ≤ a := by linarith
    have t := mul_le_mul_of_nonneg_right half (sq_nonneg (D:ℝ))
    linarith

/-- The first alternative of Theorem 4.1 extends to a coloring of the whole
graph: greedily on the remaining copies of `J'`, then balanced by Lemma 2.1,
then inside each core by Theorem 5.1. -/
theorem colorable_of_boundaryColoring (hr : 0 < r) (hD : 0 < D) (reg : G.Regular D)
    (cap : G.MultiplicityLE r) (b0 : 0 ≤ b) {ε : ℝ} {N₁ : ℕ} (ε0 : 0 < ε) (ξ0 : 0 < ξ)
    (ξ24 : ξ ≤ 1/24) (ξε : ξ ≤ ε/168) (rN6 : (r:ℝ) * Fintype.card V ≤ 6 * D)
    (large : 6 * N₁ ≤ Fintype.card V) (Nε : 240 ≤ ε * Fintype.card V)
    (run : CorePaletteConstants b ρ L ε N₁) (coloring : G.BoundaryColoring D sys.part) :
    G.Colorable D := by
  have rpos : (0:ℝ) < r := by exact_mod_cast hr
  have Dpos : (0:ℝ) < D := by exact_mod_cast hD
  have Nnonneg : (0:ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have excR : ((univ.filter fun v => sys.part v = none).card : ℝ) ≤ ξ * Fintype.card V :=
    sys.exceptional_size
  have rξN : (r:ℝ) * ξ * Fintype.card V ≤ 6 * ξ * D := by
    have h := mul_le_mul_of_nonneg_left rN6 ξ0.le
    linarith
  have outerDeg {v : V} {i : Fin k} (pv : sys.part v = some i) :
      (((sys.toCoreLabels.outerCopies G).filter (G.Incident v)).card : ℝ) ≤
        r * ξ * Fintype.card V := sys.outerDegree_le reg pv
  have room : ∀ e ∈ sys.toCoreLabels.outerCopies G \ G.boundaryCopies sys.part,
      ((sys.toCoreLabels.outerCopies G).filter (G.Incident (G.ends e).1)).card +
        ((sys.toCoreLabels.outerCopies G).filter (G.Incident (G.ends e).2)).card ≤ D + 1 := by
    intro e he
    have notB : e ∉ G.boundaryCopies sys.part := (mem_sdiff.mp he).2
    have same : ∃ i, sys.part (G.ends e).1 = some i ∧ sys.part (G.ends e).2 = some i := by
      by_contra none
      exact notB (mem_filter.mpr ⟨mem_univ _,none⟩)
    obtain ⟨i,p1,p2⟩ := same
    have d1 := outerDeg p1
    have d2 := outerDeg p2
    have quarter : 6 * ξ * (D:ℝ) ≤ D/4 := by
      have h := mul_le_mul_of_nonneg_right ξ24 Dpos.le
      linarith
    have real : ((((sys.toCoreLabels.outerCopies G).filter (G.Incident (G.ends e).1)).card +
        ((sys.toCoreLabels.outerCopies G).filter (G.Incident (G.ends e).2)).card : ℕ) : ℝ) ≤
        ((D + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast real
  obtain ⟨col₁,oc⟩ := sys.toCoreLabels.exists_outerColoring G hD room coloring
  obtain ⟨col,bal⟩ := sys.toCoreLabels.exists_balancedOuter G reg oc
  apply sys.toCoreLabels.colorable_of_realizations G bal.proper
  intro i
  obtain ⟨m,mOrd,mBip⟩ : ∃ m : ℕ,
      (sys.bip i = false → m = (univ.filter fun v => sys.part v = some i).card) ∧
      (sys.bip i = true → m = max
        (univ.filter fun v => sys.part v = some i ∧ sys.side v = true).card
        (univ.filter fun v => sys.part v = some i ∧ sys.side v = false).card) := by
    cases sys.bip i with
    | false => exact ⟨_,fun _ => rfl,fun h => Bool.noConfusion h⟩
    | true => exact ⟨_,fun h => Bool.noConfusion h,fun _ => rfl⟩
  have mBig : (Fintype.card V : ℝ)/6 < m := by
    cases hb : sys.bip i with
    | false =>
      rw [mOrd hb]
      exact sys.core_card_gt i
    | true =>
      rw [mBip hb]
      exact lt_of_lt_of_le (sys.size i true (Or.inl hb)).2 (by exact_mod_cast le_max_left _ _)
  have mLe : m ≤ Fintype.card V := by
    cases hb : sys.bip i with
    | false =>
      rw [mOrd hb]
      exact card_le_univ _
    | true =>
      rw [mBip hb]
      exact max_le (card_le_univ _) (card_le_univ _)
  have mLeR : (m:ℝ) ≤ Fintype.card V := by exact_mod_cast mLe
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have N6m : (Fintype.card V : ℝ) ≤ 6 * m := by linarith
  have large' : N₁ ≤ m := by
    have h : ((6 * N₁ : ℕ) : ℝ) ≤ Fintype.card V := by exact_mod_cast large
    push_cast at h
    have lt : (N₁ : ℝ) < m := by linarith
    exact_mod_cast lt.le
  have walks : ∀ u v, sys.toCoreLabels.Linked i u v → b * (m : ℝ)^(L-1) ≤
      ((sys.toCoreLabels.heavyGraph G (ρ * r) i).finsetWalkLength L u v).card := by
    intro u v link
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ m0 mLeR _) b0).trans
      (sys.walks i u v link)
  have outerDegree : ∀ v, sys.part v = some i →
      (((sys.toCoreLabels.outerCopies G).filter (G.Incident v)).card : ℝ) ≤ ε * r * m := by
    intro v pv
    have h := outerDeg pv
    have s1 : (r:ℝ) * ξ * Fintype.card V ≤ r * ξ * (6 * m) :=
      mul_le_mul_of_nonneg_left N6m (mul_nonneg rpos.le ξ0.le)
    have s2 : (r:ℝ) * ξ * (6 * m) ≤ r * (ε/168) * (6 * m) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ξε rpos.le)
        (mul_nonneg (by norm_num) m0)
    have s3 : 0 ≤ ε * r * m := mul_nonneg (mul_nonneg ε0.le rpos.le) m0
    linarith
  have classBound : ∀ x, (2 * ((sys.toCoreLabels.outerCopies G).filter
      fun e => col e = x).card : ℝ) ≤ ε * m := by
    intro x
    have pk : (univ.filter fun i => sys.bip i = true).card ≤ k :=
      (card_le_univ _).trans_eq (Fintype.card_fin k)
    have five := sys.count
    have classes : ∑ y : Fin D, ((sys.toCoreLabels.outerCopies G).filter
        fun e => col e = y).card = (sys.toCoreLabels.outerCopies G).card :=
      (card_eq_sum_card_fiberwise (f := col) (s := sys.toCoreLabels.outerCopies G)
        (t := univ) (fun _ _ => mem_univ _)).symm
    have natBound : D * ((sys.toCoreLabels.outerCopies G).filter fun e => col e = x).card ≤
        (sys.toCoreLabels.outerCopies G).card + 10 * D := by
      calc D * ((sys.toCoreLabels.outerCopies G).filter fun e => col e = x).card
          = ∑ _y : Fin D, ((sys.toCoreLabels.outerCopies G).filter fun e => col e = x).card := by
            rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
        _ ≤ ∑ y : Fin D, (((sys.toCoreLabels.outerCopies G).filter
            fun e => col e = y).card + 10) :=
            sum_le_sum fun y _ => (bal.sizes x y).trans (by omega)
        _ = (sys.toCoreLabels.outerCopies G).card + 10 * D := by
            rw [sum_add_distrib,classes,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
              mul_comm]
    have rb : (D:ℝ) * ((sys.toCoreLabels.outerCopies G).filter fun e => col e = x).card ≤
        (sys.toCoreLabels.outerCopies G).card + 10 * D := by exact_mod_cast natBound
    have outerCard := sys.outer_card_le reg ξ0.le
    have oc2 : (2 * (sys.toCoreLabels.outerCopies G).card : ℝ) ≤
        7 * ξ * Fintype.card V * D := by
      have u := mul_le_mul_of_nonneg_right excR Dpos.le
      have w : (r:ℝ) * Fintype.card V * (ξ * Fintype.card V) ≤
          6 * D * (ξ * Fintype.card V) :=
        mul_le_mul_of_nonneg_right rN6 (mul_nonneg ξ0.le Nnonneg)
      linarith
    have two : (2 * ((sys.toCoreLabels.outerCopies G).filter fun e => col e = x).card : ℝ) ≤
        7 * ξ * Fintype.card V + 20 := by
      have h : (D:ℝ) * (2 * ((sys.toCoreLabels.outerCopies G).filter
          fun e => col e = x).card) ≤ D * (7 * ξ * Fintype.card V + 20) := by
        linarith
      exact le_of_mul_le_mul_left h Dpos
    have A := mul_le_mul_of_nonneg_right ξε Nnonneg
    have B := mul_le_mul_of_nonneg_left N6m ε0.le
    have z : 0 ≤ ε * (m:ℝ) := mul_nonneg ε0.le m0
    linarith
  exact sys.toCoreLabels.core_realization G hr hD reg bal i m run cap mOrd mBip large' walks
    outerDegree classBound

/-- Theorem 6.1 for a graph with a partition into cores, given the
conclusion of Theorem 4.1 for that partition. -/
theorem fiveTight_of_alternative (hr : 0 < r) (hD : 0 < D) (reg : G.Regular D)
    (cap : G.MultiplicityLE r) (b0 : 0 ≤ b) {a ε : ℝ} {N₁ : ℕ} (ε0 : 0 < ε) (ξ0 : 0 < ξ)
    (ξ24 : ξ ≤ 1/24) (ξa : ξ ≤ a/42) (ξε : ξ ≤ ε/168)
    (rN6 : (r:ℝ) * Fintype.card V ≤ 6 * D) (N100 : 100 ≤ Fintype.card V)
    (large : 6 * N₁ ≤ Fintype.card V) (Nε : 240 ≤ ε * Fintype.card V)
    (run : CorePaletteConstants b ρ L ε N₁) (bad : ¬ G.OneFactorization D)
    (alt : 1 ≤ k → (∀ i, 3 ≤ (univ.filter fun v => sys.part v = some i).card) →
      (r : ℝ) * (univ.filter fun v => sys.part v = none).card ≤ a * D →
      (∀ v, sys.part v ≠ none → ((G.boundaryGraph sys.part).degree v : ℝ) ≤ a * D) →
      (r : ℝ) * (G.boundaryCopies sys.part).card ≤ a * (D : ℝ)^2 →
      G.BoundaryColoring D sys.part ∨ G.FiveShoreStructure D sys.part) :
    ∃ X : Fin 5 → Finset V, G.TightFamily D X ∧ ((univ : Finset V) \ univ.biUnion X).card = 5 := by
  obtain ⟨exc,deg,edges⟩ := sys.boundary_bounds reg hr hD ξ0 ξa rN6
  have k1 : 1 ≤ k := sys.one_le_count (by omega) (by linarith)
  rcases alt k1 (fun i => by have := sys.core_card_ge N100 i; omega) exc deg edges with
    coloring | shores
  · exact absurd ((G.colorable_iff_oneFactorization_of_regular reg).mp
      (sys.colorable_of_boundaryColoring hr hD reg cap b0 ε0 ξ0 ξ24 ξε rN6 large Nε run
        coloring)) bad
  · have k5 := shores.1
    subst k5
    exact fiveTight_of_shores G shores (fun i => by have := sys.core_card_ge N100 i; omega)

end CoreSystem

/-- Theorem 6.1, given Theorem 4.1. -/
theorem fiveTight_of_boundary (boundary : BoundaryAlternativeTheorem) : FiveTightTheorem := by
  intro c cp c1
  obtain ⟨a,apos,D₀,_,alt⟩ := boundary
  have pal : ∀ (b ρ : ℝ) (L : ℕ), ∃ ε : ℝ, 0 < ε ∧ ∃ N₁ : ℕ,
      (0 < b → b ≤ 1 → 0 < ρ → ρ ≤ 1 → 3 ≤ L → Odd L → CorePaletteConstants b ρ L ε N₁) := by
    intro b ρ L
    by_cases h : 0 < b ∧ b ≤ 1 ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 3 ≤ L ∧ Odd L
    · obtain ⟨ε,εp,N₁,_,run⟩ :=
        core_palette b ρ h.1 h.2.1 h.2.2.1 h.2.2.2.1 L h.2.2.2.2.2 h.2.2.2.2.1
      exact ⟨ε,εp,N₁,fun _ _ _ _ _ _ => run⟩
    · exact ⟨1,one_pos,0,fun h1 h2 h3 h4 h5 h6 => absurd ⟨h1,h2,h3,h4,h5,h6⟩ h⟩
  choose εp εpPos Np run using pal
  have ξpos : ∀ (b ρ : ℝ) (L : ℕ), 0 < b → b ≤ 1 → 0 < ρ → ρ ≤ 1 → 3 ≤ L → Odd L →
      0 < min (1/24 : ℝ) (min (a/42) (εp b ρ L/168)) := fun b ρ L _ _ _ _ _ _ =>
    lt_min (by norm_num)
      (lt_min (div_pos apos (by norm_num)) (div_pos (εpPos b ρ L) (by norm_num)))
  obtain ⟨ε,εpos,list,okList,partition⟩ :=
    WeightedPartition.partition_into_cores
      (fun b ρ L => min (1/24 : ℝ) (min (a/42) (εp b ρ L/168))) cp c1 ξpos
  obtain ⟨M,hM⟩ : ∃ M : Fin 20 → ℕ, ∀ j, M j =
      max (6 * Np (list j).1 (list j).2.1 (list j).2.2)
        (Nat.ceil (240 / εp (list j).1 (list j).2.1 (list j).2.2)) := ⟨_,fun _ => rfl⟩
  refine ⟨max (max (6 * D₀ + 6) 100) (univ.sup M),
    lt_of_lt_of_le (by norm_num : 0 < 100) ((le_max_right _ _).trans (le_max_left _ _)),?_⟩
  intro D r V E _ _ G hr hD large even reg feasible cap dense bad
  have N100 : 100 ≤ Fintype.card V := (le_max_right _ _).trans ((le_max_left _ _).trans large)
  have ND₀ : 6 * D₀ + 6 ≤ Fintype.card V := (le_max_left _ _).trans ((le_max_left _ _).trans large)
  have NM (j : Fin 20) : M j ≤ Fintype.card V :=
    (le_sup (f := M) (mem_univ j)).trans ((le_max_right _ _).trans large)
  have Npos : 0 < Fintype.card V := by omega
  have rpos : (0:ℝ) < r := by exact_mod_cast hr
  have Dpos : (0:ℝ) < D := by exact_mod_cast hD
  have rN6 : (r:ℝ) * Fintype.card V ≤ 6 * D := by
    have cD := mul_pos cp Dpos
    linarith
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp Npos
  have maxDeg : G.maxDegree ≤ D := Finset.sup_le fun v _ => (reg v).le
  have room : D ≤ r * (Fintype.card V - 1) := by
    have h := G.maxDegree_le_multiplicity_order cap
    have d := G.degree_le_maxDegree v₀
    rw [reg v₀] at d
    exact d.trans h
  have denseDiv : (Fintype.card V : ℝ) ≤ (6 - c) * ((D:ℝ)/r) := by
    rw [← mul_div_assoc,le_div_iff₀ rpos]
    linarith
  have noDeficit : (∑ v, ((D - G.degree v : ℕ) : ℝ)) ≤ ε * Fintype.card V * D := by
    have zero : (∑ v, ((D - G.degree v : ℕ) : ℝ)) = 0 :=
      sum_eq_zero fun v _ => by rw [reg v,Nat.sub_self,Nat.cast_zero]
    rw [zero]
    exact mul_nonneg (mul_nonneg (le_of_lt εpos) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hD₀ : D₀ * r ≤ D := by
    have h : ((6 * D₀ + 6 : ℕ) : ℝ) ≤ Fintype.card V := by exact_mod_cast ND₀
    push_cast at h
    have scaled := mul_le_mul_of_nonneg_right h rpos.le
    have real : (D₀ : ℝ) * r ≤ D := by linarith
    exact_mod_cast real
  obtain ⟨j,k,⟨sys⟩⟩ := partition V E G r D hr hD cap Npos maxDeg room denseDiv noDeficit
  have okj := okList j
  have NMj := NM j
  rw [hM j] at NMj
  have large6 : 6 * Np (list j).1 (list j).2.1 (list j).2.2 ≤ Fintype.card V :=
    (le_max_left _ _).trans NMj
  have Nε : 240 ≤ εp (list j).1 (list j).2.1 (list j).2.2 * Fintype.card V := by
    have c1 := Nat.le_ceil (240 / εp (list j).1 (list j).2.1 (list j).2.2)
    have c2 : ((Nat.ceil (240 / εp (list j).1 (list j).2.1 (list j).2.2) : ℕ) : ℝ) ≤
        Fintype.card V := by exact_mod_cast (le_max_right _ _).trans NMj
    have h := (div_le_iff₀ (εpPos (list j).1 (list j).2.1 (list j).2.2)).mp (c1.trans c2)
    linarith
  exact sys.fiveTight_of_alternative hr hD reg cap okj.1.le (εpPos _ _ _)
    (ξpos _ _ _ okj.1 okj.2.1 okj.2.2.1 okj.2.2.2.1 okj.2.2.2.2.1 okj.2.2.2.2.2)
    (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) rN6 N100 large6 Nε
    (run _ _ _ okj.1 okj.2.1 okj.2.2.1 okj.2.2.2.1 okj.2.2.2.2.1 okj.2.2.2.2.2) bad
    (fun k1 cores exc deg edges => alt D r V E G k sys.part hr hD₀ reg even cap
      (fun S odd => G.odd_cut_of_regular_noOverfull reg feasible.2 odd) k1 sys.count cores exc
      deg edges)

/-- Theorem 1.2, given Theorem 4.1: the proof of Theorem 6.1 above followed
by the counting of the five tight odd sets. -/
theorem regular_of_boundary (boundary : BoundaryAlternativeTheorem) : RegularCharacterization :=
  regular_of_fiveTight (fiveTight_of_boundary boundary)

end Overfull.V64
