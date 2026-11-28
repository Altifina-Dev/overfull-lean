import Overfull.CriticalSecondPalette
import Overfull.CriticalMiddleCharge

/-! The selected rows have disjoint sets of bad colours after their
respective first colours have been removed. -/
namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} (c : PEC G (Fin D))

private theorem separate_after_shift {x y z t : V} (nv : 7≤Fintype.card V) (nd : 13≤D)
    (hole : Hole c x y) (nc : ¬G.lineGraph.Colorable D) (maxD : G.maxDegree≤D)
    {q : ℝ} (small : (G.degree x:ℝ)+q≤D) {a j b : Fin D}
    (xz : c.col x z=some a) (ya : c.IsFree y a) (xt : c.col x t=some j)
    (ja : j≠a) (jy : j∈badColours c q y) (ba : b≠a)
    (bz : b∈badColours c q z) (bt : b∈badColours c q t) : False := by
  obtain ⟨f,hf,xy,za,_,off⟩ := shift_preserves_other c hole xz ya
  have sel : a∈badColours f q z := mem_filter.mpr ⟨mem_univ _,Or.inl za⟩
  have jy' := (bad_iff_of_colour c (off j ja y)).mpr jy
  have bz' := (bad_iff_of_colour c (off b ba z)).mpr bz
  obtain ⟨u,col,high⟩ := high_edge_in_second_row f nv nd hf nc maxD small xy sel
    ((off j ja x t).mpr xt) ja jy' (mem_union_left _ bz')
  exact not_lt_of_ge high ((bad_iff c q t b).mp bt u ((off b ba t u).mp col))

theorem selected_rows_pairwise {x y : V} (nv : 7≤Fintype.card V) (nd : 13≤D)
    (hole : Hole c x y) (nc : ¬G.lineGraph.Colorable D) (maxD : G.maxDegree≤D)
    {q : ℝ} (small : (G.degree x:ℝ)+q≤D) :
    ((selectedRows c q x y) : Set V).PairwiseDisjoint (otherBad c q x) := by
  classical
  intro z hz t ht zt
  change Disjoint (otherBad c q x z) (otherBad c q x t)
  apply Finset.disjoint_left.mpr
  intro b zb tb
  obtain ⟨_,a,sy,xz⟩ := mem_filter.mp hz
  obtain ⟨_,j,jy,xt⟩ := mem_filter.mp ht
  have ja : j≠a := fun e => zt (c.col_proper xz (e ▸ xt))
  have ba : b≠a := fun e => (mem_filter.mp zb).2 (e ▸ xz)
  have bz := (mem_filter.mp zb).1
  have bt := (mem_filter.mp tb).1
  rcases (mem_filter.mp sy).2 with ya|⟨w,yw,low⟩
  · exact separate_after_shift c nv nd hole nc maxD small xz ya xt ja jy ba bz bt
  have out := mem_compl.mp (row_containment c nv nd hole nc maxD small z hz zb)
  have bound : G.degree x+G.degree w<D := by
    exact_mod_cast (show (G.degree x:ℝ)+G.degree w<D by linarith)
  obtain ⟨d,hd⟩ := card_pos.mp ((by decide : 0<2).trans_le (common_missing c hole bound))
  obtain ⟨dx,dw⟩ := mem_inter.mp hd
  have cardY := missing_exact_at c (hole.reverse c)
  have degreeY := (G.degree_le_maxDegree y).trans maxD
  obtain ⟨h,hy⟩ := card_pos.mp (show 0<(missing c y).card by omega)
  have freeH := (mem_missing ..).mp hy
  have bh : b≠h := fun e => out (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,Or.inl (e ▸ freeH)⟩))
  have bd : b≠d := fun e => out (mem_union_right _ (e ▸ dx))
  have ad : a≠d := fun e => (mem_missing ..).mp dx z (e ▸ xz)
  obtain ⟨f,hf,_,fa,fix,_,fy,keep⟩ := low_switch c hole nc low yw freeH
    ((mem_missing ..).mp dx) ((mem_missing ..).mp dw) ad
  have same (v) := bad_iff_of_colour c (q:=q) (fun u => keep v u b ba bh bd)
  exact separate_after_shift f nv nd hf nc maxD small ((fix z).trans xz) fa
    ((fix t).trans xt) ja (fy ▸ jy) ba ((same z).mpr bz) ((same t).mpr bt)

end Overfull.CaoChen
