import Overfull.V64OneStepSplit
import Overfull.V64PaletteBisection
import Overfull.V64PaletteGluing

/-! Invariants propagated down the bisection tree. At every sufficiently
large remaining multiplicity cap the original heavy pairs are again usable. -/

namespace Overfull.V64.Marking

open Finset
open scoped Classical

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]

def heavyBounds (R : SimpleGraph V) (G : Multigraph V E) (ρ : ℝ) (h : ℕ) : Prop :=
  ∀ e ∈ R.edgeSet, ρ*(2:ℝ)^h/4 - 2 ≤ (G.bundle e).card ∧
    ((G.bundle e).card:ℝ) ≤ (2:ℝ)^h/2 + 2

def rowBound (P : V → Finset I) (ε : ℝ) (m h : ℕ) : Prop :=
  ∀ x, (Fintype.card I-(P x).card:ℕ) ≤ ε*(m:ℝ)*(2:ℝ)^h/2 + 4*(m:ℝ)^(2/3:ℝ)

theorem child_heavyBounds (R : SimpleGraph V) (G : Multigraph V E) (S : CoreShape V)
    {P : V → Finset I} {C : Finset I} {F : Finset E} {L h : ℕ} {a ρ : ℝ}
    (split : PaletteDivision G P S (2^h) L a C F) (old : heavyBounds R G ρ (h+1)) (b : Bool) :
    heavyBounds R (G.onEdges (childSet b F)) ρ h := by
  intro e he
  obtain ⟨low, high⟩ := old e he
  obtain ⟨_, hl, hh⟩ := split.bundle b e
  have hl' : 2*(((G.onEdges (childSet b F)).bundle e).card:ℝ) ≤ (G.bundle e).card+2 := by exact_mod_cast hl
  have hh' : ((G.bundle e).card:ℝ) ≤ 2*((G.onEdges (childSet b F)).bundle e).card+2 := by exact_mod_cast hh
  rw [pow_succ] at low high
  constructor <;> nlinarith

theorem child_rowBound (G : Multigraph V E) (S : CoreShape V) {P : V → Finset I}
    {C : Finset I} {F : Finset E} {L h : ℕ} {a ε : ℝ} (split : PaletteDivision G P S (2^h) L a C F)
    (old : rowBound P ε S.size (h+1)) (b : Bool) : rowBound (subPalette P (childSet b C)) ε S.size h := by
  intro x
  rw [subPalette_missing]
  have up := (abs_le.mp (split.omissions b x)).2
  have bound := old x
  rw [pow_succ] at bound
  linarith

omit [Fintype I] in
theorem child_balanced (S : CoreShape V) (P : V → Finset I) (C : Finset I)
    (bal : balancedColumns P S) : balancedColumns (subPalette P C) S := by
  cases S with
  | ordinary => intro i; simpa only [subPalette_mem] using bal i.val
  | bipartite A B => intro i; simpa only [subPalette_mem] using bal i.val

theorem tree_fits_subgraph (S : CoreShape V) {G H : SimpleGraph V} (fit : S.fits H) (sub : G ≤ H) :
    S.fits G := by
  cases S with
  | ordinary => trivial
  | bipartite A B => exact ⟨fit.1, fit.2.1, fun _ _ adj => fit.2.2 _ _ (sub adj)⟩

theorem walkCount_mono {R D : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel D.Adj]
    (sub : R ≤ D) (n : ℕ) (u v : V) :
    (R.finsetWalkLength n u v).card ≤ (D.finsetWalkLength n u v).card := by
  rw [← R.card_set_walk_length_eq, ← D.card_set_walk_length_eq]
  let f (p : {p : R.Walk u v // p.length = n}) : {p : D.Walk u v // p.length = n} :=
    ⟨p.val.mapLe sub, (p.val.length_mapLe sub).trans p.property⟩
  apply Fintype.card_le_of_injective f
  intro p q eq
  apply Subtype.ext (SimpleGraph.Walk.ext_support ?_)
  have same := congrArg (fun z : {p : D.Walk u v // p.length = n} => z.val.support) eq
  simpa [f] using same

omit [Fintype V] in
theorem heavy_subgraph {R : SimpleGraph V} (G : Multigraph V E) {ρ : ℝ} {h : ℕ}
    (ρone : ρ ≤ 1) (big : 16 ≤ ρ*(2:ℝ)^h) (bounds : heavyBounds R G ρ h) :
    R ≤ goodBundleGraph G (2^h) := by
  rw [← SimpleGraph.edgeSet_subset_edgeSet]
  intro e he
  rw [goodBundleGraph, SimpleGraph.edgeSet_fromEdgeSet]
  refine ⟨?_, R.not_isDiag_of_mem_edgeSet he⟩
  obtain ⟨lower, upper⟩ := bounds e he
  have full : 16 ≤ (2:ℝ)^h := big.trans (by
    simpa using mul_le_mul_of_nonneg_right ρone (show 0 ≤ (2:ℝ)^h by positivity))
  have neq : (2:ℕ)^h ≠ 1 := by exact_mod_cast (show (2:ℝ)^h ≠ 1 by linarith)
  change goodCount (2^h) (G.bundle e).card
  rw [goodCount, ite_eq_right neq]
  constructor
  · exact_mod_cast (show (0:ℝ) < (G.bundle e).card by linarith)
  · exact_mod_cast (show ((G.bundle e).card:ℝ) < (2:ℝ)^h by linarith)

omit [Fintype V] in
theorem good_pairs_below_cap (G : Multigraph V E) (h : ℕ) {e : Sym2 V}
    (he : e ∈ (goodBundleGraph G (2^(h+1))).edgeSet) :
    0 < (G.bundle e).card ∧ (G.bundle e).card < 2*2^h := by
  rw [goodBundleGraph, SimpleGraph.edgeSet_fromEdgeSet] at he
  have hgood : goodCount (2^(h+1)) (G.bundle e).card := he.1
  have pos : 0 < 2^h := pow_pos (by decide) _
  simpa only [pow_succ', goodCount, ite_eq_right (show 2*2^h ≠ 1 by omega)] using hgood

theorem tree_fit_child (G : Multigraph V E) (S : CoreShape V) (fit : S.fits G.bundleSupport) (F : Finset E) :
    S.fits (G.onEdges F).bundleSupport := tree_fits_subgraph S fit (G.restricted_support_le F)

end Overfull.V64.Marking
