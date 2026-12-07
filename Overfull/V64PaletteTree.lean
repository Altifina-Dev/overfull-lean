import Overfull.V64PaletteTreeBounds
import Overfull.V64SimplePaletteLeaf

/-! Coloring both children at every division. The root's heavy-pair
graph refreshes the walk bound above the restart height; below it only
a fixed finite menu of successively smaller walk coefficients is needed. -/

namespace Overfull.V64.Marking

open Finset
open scoped Classical

noncomputable local instance (priority := 2000) (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _

def walkDensity {V : Type} [Fintype V] (D : SimpleGraph V) [DecidableRel D.Adj]
    (S : CoreShape V) (a : ℝ) (L : ℕ) : Prop :=
  ∀ x y, S.admissible x y → a*(S.size:ℝ)^(L-1) ≤ (D.finsetWalkLength L x y).card

noncomputable def heavyBundleGraph {V E : Type} [Fintype E] (G : Multigraph V E) (θ : ℝ) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | θ ≤ ((G.bundle e).card : ℝ)}

private theorem pass_columns {V I : Type} [Fintype V] [Fintype I] (S : CoreShape V)
    (P : V → Finset I) (C : Finset I) {ε : ℝ} (parent : columnMissing S P ε) :
    columnMissing S (subPalette P C) ε := by
  cases S with
  | ordinary => intro i; simpa only [subPalette_mem] using parent i.val
  | bipartite A B => intro i; simpa only [subPalette_mem] using parent i.val

private theorem leaf_order (η : ℝ) (pos : 0 < η) :
    ∃ B : ℕ, ∀ m ≥ B, 4*(m:ℝ)^(2/3:ℝ) ≤ η*m/2 := by
  obtain ⟨B, _, bound⟩ := bisection_order 1 (by decide) (η/4) 1 (by positivity) (by norm_num)
  refine ⟨B, fun m hm => ?_⟩
  obtain ⟨_, _, _, route, _⟩ := bound m hm
  have room := route 0 (Nat.zero_le _)
  simp at room
  have ceil := Nat.le_ceil (2*degreeTolerance m)
  change _ ≤ (requestCap m : ℝ) at ceil
  unfold degreeTolerance at ceil
  linarith [Nat.cast_nonneg (α := ℝ) (visitCap m)]

private theorem empty_shore_supply {V E I : Type} [Fintype V] [Fintype E]
    (G : Multigraph V E) (P : V → Finset I) (S : CoreShape V) (fit : S.fits G.bundleSupport)
    (empty : ¬properShores S) : PaletteSupply G P := by
  have none (e : E) : False := by
    rcases S with _ | ⟨A,B⟩
    · exact empty trivial
    · have he := (G.edge_mem_bundleSupport (G.unorderedEnds e)).mpr ⟨e, G.mem_bundle_iff.mpr rfl⟩
      have adj : G.bundleSupport.Adj (G.ends e).1 (G.ends e).2 := he
      rcases fit.2.2 _ _ adj with ⟨ha,hb⟩ | ⟨hb,ha⟩
      · exact empty ⟨⟨_,ha⟩,⟨_,hb⟩⟩
      · exact empty ⟨⟨_,ha⟩,⟨_,hb⟩⟩
  exact ⟨fun e => (none e).elim, fun _ e => (none e).elim, fun _ e => (none e).elim⟩

set_option maxHeartbeats 1500000 in
/-- Uniform prescribed-palette theorem on finite vertex labels.
Both recursive branches contain the physical copies chosen by the
one-step bisection, and at height zero the simple palette theorem applies. -/
theorem multigraph_palette_fin (b ρ : ℝ) (bp : 0 < b) (rp : 0 < ρ) (rle : ρ ≤ 1)
    (L : ℕ) (odd : Odd L) (long : 3 ≤ L) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, 0 < N ∧ ∀ (n r : ℕ) (E I : Type) [Fintype E] [Fintype I]
      (G : Multigraph (Fin n) E) (P : Fin n → Finset I) (S : CoreShape (Fin n))
      (_ : 0 < r) (_ : G.MultiplicityLE r) (_ : S.fits G.bundleSupport) (_ : N ≤ S.size)
      (_ : walkDensity (heavyBundleGraph G (ρ*r)) S b L) (_ : ∀ x, (P x).card = G.degree x)
      (_ : ∀ x, (Fintype.card I-(P x).card:ℕ) ≤ ε*r*S.size)
      (_ : balancedColumns P S) (_ : columnMissing S P ε), PaletteRealization G P := by
  obtain ⟨p, restart, _⟩ := PaletteBisection.exists_least_restart rp
  let d := (1/2:ℝ)^(L+1)
  have dp : 0 < d := by dsimp [d]; positivity
  have dle : d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let score (h : ℕ) := b*d^(p-h)
  have sp (h : ℕ) : 0 < score h := mul_pos bp (pow_pos dp _)
  obtain ⟨η, ηpos, N₁, N₁pos, leaf⟩ := simple_leaf_uniform (score 0) (sp 0) L odd long
  obtain ⟨B, absorb⟩ := leaf_order η ηpos
  have existsM (j : ℕ) := palette_bisection (b*d^j) (mul_pos bp (pow_pos dp _)) L odd long
  let M (j : ℕ) := (existsM j).choose
  let N := max N₁ (max B ((range (p+1)).sup M))
  refine ⟨η,ηpos,N,N₁pos.trans_le (le_max_left ..),fun n r E I _ _ G P S hr cap fit large rootWalk rows miss bal cols => ?_⟩
  apply realize_of_supply G P rows
  by_cases empty : ¬properShores S
  · exact empty_shore_supply G P S fit empty
  have shapes : properShores S := not_not.mp empty
  let R := heavyBundleGraph G (ρ*r)
  have stepSize (h : ℕ) : M (p-h) ≤ S.size := by
    apply le_trans _ large
    exact (le_sup (s := range (p+1)) (f := M) (mem_range.mpr (by omega))).trans
      ((le_max_right ..).trans (le_max_right ..))
  have recurse (h : ℕ) : ∀ (F J : Type) [Fintype F] [Fintype J] (H : Multigraph (Fin n) F)
      (Q : Fin n → Finset J), H.MultiplicityLE (2^h) → S.fits H.bundleSupport →
      (∀ x, (Q x).card = H.degree x) → balancedColumns Q S → columnMissing S Q η →
      heavyBounds R H ρ h → rowBound Q η S.size h →
      walkDensity (goodBundleGraph H (2^h)) S (score h) L → PaletteSupply H Q := by
    induction h with
    | zero =>
      intro F J _ _ H Q hc hf hrow hbal hcol _ hmiss walks
      have simple : H.MultiplicityLE 1 := by simpa using hc
      rw [pow_zero, goodBundleGraph_one H simple] at walks
      apply leaf n F J H Q S simple (by convert hf) ((le_max_left N₁ _).trans large)
        (fun x y xy => by convert walks x y xy) hrow _ (by convert hbal) (by convert hcol)
      intro x
      have up := hmiss x
      have bound := absorb S.size ((le_max_left B _).trans ((le_max_right N₁ _).trans large))
      simp only [pow_zero, mul_one] at up
      linarith
    | succ h ih =>
      intro F J _ _ H Q hc hf hrow hbal hcol heavy hmiss walks
      let a := score (h+1)
      have split := (existsM (p-(h+1))).choose_spec.2
      have hc' : H.MultiplicityLE (2*2^h) := by simpa only [pow_succ'] using hc
      obtain ⟨C,F₁,w⟩ := split (Fin n) F J H Q S (2^h) (pow_pos (by decide) _)
        (stepSize (h+1)) hf shapes hc' hrow hbal (goodBundleGraph H (2^(h+1)))
        (fun _ he => good_pairs_below_cap H h he) walks
      have child (z : Bool) : PaletteSupply (H.onEdges (childSet z F₁)) (subPalette Q (childSet z C)) := by
        let H' := H.onEdges (childSet z F₁)
        let Q' := subPalette Q (childSet z C)
        have cap' : H'.MultiplicityLE (2^h) := by
          intro x y
          simpa only [H', Multigraph.bundle_mk, Multigraph.multiplicity] using (w.bundle z s(x,y)).1
        have heavy' := child_heavyBounds R H S w heavy z
        apply ih _ _ H' Q' cap' (tree_fit_child H S hf _) (fun x => (subPalette_card ..).trans (w.row z x).symm)
          (by convert child_balanced S Q _ hbal) (by convert pass_columns S Q _ hcol) heavy'
          (child_rowBound H S w hmiss z)
        intro x y xy
        by_cases tall : p ≤ h
        · have enough : 16 ≤ ρ*(2:ℝ)^h := restart.trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) tall) rp.le)
          have sub := heavy_subgraph H' rle enough heavy'
          have mono : ((R.finsetWalkLength L x y).card : ℝ) ≤
              ((goodBundleGraph H' (2^h)).finsetWalkLength L x y).card := by
            exact_mod_cast walkCount_mono sub L x y
          have supply := (rootWalk x y xy).trans mono
          simpa [score, Nat.sub_eq_zero_of_le tall, R, H'] using supply
        · have eq : score h = a*d := by
            dsimp [score,a]
            rw [show p-h = p-(h+1)+1 by omega, pow_succ]
            ring
          rw [eq]
          exact w.walks z x y xy
      exact glue_supplies H Q F₁ C (child true) (child false)
  let t := Nat.clog 2 (2*r)
  obtain ⟨low, high⟩ := PaletteBisection.root_cap hr
  have tcap : G.MultiplicityLE (2^t) := fun x y => (cap x y).trans (by dsimp [t]; omega)
  have heavyRoot (e : Sym2 (Fin n)) (he : e ∈ R.edgeSet) : ρ*r ≤ ((G.bundle e).card:ℝ) := by
    rw [show R.edgeSet = _ from SimpleGraph.edgeSet_fromEdgeSet _] at he
    exact he.1
  have maxQ (e : Sym2 (Fin n)) : (G.bundle e).card ≤ r := by
    induction e using Sym2.inductionOn with
    | _ x y => simpa only [G.bundle_mk, Multigraph.multiplicity] using cap x y
  have rootLo : (2:ℝ)*r ≤ 2^t := by exact_mod_cast low
  have rootHi : (2:ℝ)^t < 4*r := by exact_mod_cast high
  apply recurse t E I G P tcap fit rows bal cols
  · intro e he
    have mass := heavyRoot e he
    have upper : ((G.bundle e).card:ℝ) ≤ r := by exact_mod_cast maxQ e
    constructor <;> nlinarith only [mass, upper, rootLo, mul_le_mul_of_nonneg_left rootHi.le rp.le]
  · intro x
    have bound := miss x
    have slope := mul_le_mul_of_nonneg_left rootLo (show 0 ≤ η*(S.size:ℝ) by positivity)
    nlinarith only [bound,slope, Real.rpow_nonneg (Nat.cast_nonneg S.size) (2/3:ℝ)]
  · have sub : R ≤ goodBundleGraph G (2^t) := by
      rw [← SimpleGraph.edgeSet_subset_edgeSet]
      intro e he
      rw [goodBundleGraph, SimpleGraph.edgeSet_fromEdgeSet]
      refine ⟨?_, R.not_isDiag_of_mem_edgeSet he⟩
      change goodCount (2^t) (G.bundle e).card
      rw [goodCount, ite_eq_right (show (2:ℕ)^t ≠ 1 by dsimp [t]; omega)]
      have positive := (show 0 < ρ*r by positivity).trans_le (heavyRoot e he)
      exact ⟨by exact_mod_cast positive, (maxQ e).trans_lt (by dsimp [t]; omega)⟩
    intro x y xy
    have coeff : score t ≤ b := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ dp.le dle (n := p-t)) bp.le
    exact (mul_le_mul_of_nonneg_right coeff (by positivity)).trans
      ((rootWalk x y xy).trans (by exact_mod_cast walkCount_mono sub L x y))

end Overfull.V64.Marking
