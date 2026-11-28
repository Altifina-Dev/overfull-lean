import Overfull.CriticalTwoEdgeBound
import Overfull.CriticalSwitchRows
import Overfull.CriticalSelectedRows

/-! The row-containment conclusion of Lemma 12 of Cao and Chen. -/

namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} (c : PEC G (Fin D))

theorem high_edge_in_selected_row {x y z : V} (nv : 7≤Fintype.card V) (nd : 13≤D)
    (hole : Hole c x y) (nc : ¬G.lineGraph.Colorable D) (maxD : G.maxDegree≤D)
    {q : ℝ} (small : (G.degree x:ℝ)+q≤D)
    {a b : Fin D} (xz : c.col x z=some a) (sel : a∈badColours c q y) (ab : a≠b)
    (wanted : b∈badColours c q y ∪ missing c x) : ∃ v, c.col z v=some b ∧ q≤G.degree v := by
  classical
  rcases (mem_filter.mp sel).2 with free|⟨w,yw,low⟩
  · exact high_second_edge c nv nd hole nc maxD xz free ab small wanted
  have raw : G.degree x+G.degree w<D := by
    exact_mod_cast (show (G.degree x:ℝ)+G.degree w<D by linarith)
  obtain ⟨h,hh⟩ := card_pos.mp ((by decide : 0<2).trans_le (common_missing c hole raw))
  obtain ⟨hx,hw⟩ := mem_inter.mp hh
  have deg := (G.degree_le_maxDegree y).trans maxD
  have posY := missing_exact_at c (hole.reverse c)
  obtain ⟨t,ht⟩ := card_pos.mp (show 0<(missing c y).card by omega)
  have yt := (mem_missing ..).mp ht
  obtain ⟨f,hf,fa,atX,atY,rows,_⟩ :=
    low_switch_rows c hole nc low yw yt ((mem_missing ..).mp hx) ((mem_missing ..).mp hw)
  have xz' := (atX z).trans xz
  have same : missing f x=missing c x := by
    ext u
    simp only [mem_missing,PEC.IsFree,atX]
  have back (v) (hv : v∈badColours c q y ∪ missing c x) (av : a≠v) :
      ∃ w, f.col z w=some v ∧ q≤G.degree w :=
    high_second_edge f nv nd hf nc maxD xz' fa av small (by rwa [atY,same])
  have zy : z≠y := fun eq => by rw [eq,hole.2.1] at xz; contradiction
  have zw : z≠w := by
    obtain ⟨g,hg,_⟩ := shift_hole hf xz' fa
    have zhigh := hole_degree_sum g hg nc
    intro eq
    rw [eq] at zhigh
    omega
  rcases rows z zy zw with fix|perm
  · obtain ⟨v,hv,high⟩ := back b wanted ab
    exact ⟨v,(fix v).symm.trans hv,high⟩
  · have at' : a≠t := fun eq => yt w (eq ▸ yw)
    have ah : a≠h := fun eq => (mem_missing ..).mp hx z (eq ▸ xz)
    have t_in : t∈badColours c q y :=
      mem_filter.mpr ⟨mem_univ _,Or.inl yt⟩
    have wb : Equiv.swap h t b∈badColours c q y ∪ missing c x := by
      by_cases bh : b=h
      · simpa [bh] using (mem_union_left (missing c x) t_in)
      by_cases bt : b=t
      · simpa [bt] using (mem_union_right (badColours c q y) hx)
      rwa [Equiv.swap_apply_of_ne_of_ne bh bt]
    have neq : a≠Equiv.swap h t b := by
      intro eq
      apply ab
      have pair := congrArg (Equiv.swap h t) eq
      simpa [Equiv.swap_apply_of_ne_of_ne ah at'] using pair
    obtain ⟨v,hv,high⟩ := back _ wb neq
    refine ⟨v,?_,high⟩
    rw [perm v] at hv
    cases loc : c.col z v with
    | none => simp [loc] at hv
    | some t' =>
      rw [loc,Option.map_some,Option.some.injEq] at hv
      exact congrArg some ((Equiv.swap h t).injective hv)

theorem row_containment {x y : V} (nv : 7≤Fintype.card V) (nd : 13≤D)
    (hole : Hole c x y) (nc : ¬G.lineGraph.Colorable D) (maxD : G.maxDegree≤D)
    {q : ℝ} (small : (G.degree x:ℝ)+q≤D) :
    ∀ z ∈ selectedRows c q x y, otherBad c q x z ⊆ (badColours c q y ∪ missing c x)ᶜ := by
  intro z hz b hb
  obtain ⟨_,a,sel,edge⟩ := mem_filter.mp hz
  obtain ⟨bad,ne⟩ := mem_filter.mp hb
  apply mem_compl.mpr
  intro wanted
  have ab : a≠b := fun eq => ne (eq ▸ edge)
  obtain ⟨v,hv,high⟩ := high_edge_in_selected_row c nv nd hole nc maxD small edge sel ab wanted
  exact not_lt_of_ge high ((bad_iff c q z b).mp bad v hv)

end Overfull.CaoChen
