import Overfull.CriticalRowContainment
import Overfull.CriticalShiftTransfer

/-! Two successive applications of the first row estimate to the same
critical graph, with the uncoloured edge moved once. -/

namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} (c : PEC G (Fin D))

private theorem second_after_missing {x y z t : V} (nv : 7≤Fintype.card V) (nd : 13≤D)
    (hole : Hole c x y) (nc : ¬G.lineGraph.Colorable D) (maxD : G.maxDegree≤D)
    {q : ℝ} (small : (G.degree x:ℝ)+q≤D) {a b p : Fin D}
    (xz : c.col x z=some a) (ya : c.IsFree y a)
    (xt : c.col x t=some b) (ba : b≠a) (bad : b∈badColours c q z) (xp : c.IsFree x p) :
    ∃ u, c.col t u=some p ∧ q≤G.degree u := by
  obtain ⟨f,hf,_,_,fix,off⟩ := shift_preserves_other c hole xz ya
  have sameB := off b ba
  have nextRow := (bad_iff_of_colour c (sameB z)).mpr bad
  have bp : b≠p := fun eq => xp t (eq ▸ xt)
  have pa : p≠a := fun eq => xp z (eq ▸ xz)
  obtain ⟨u,col,high⟩ := high_edge_in_selected_row f nv nd hf nc maxD small
    ((sameB x t).mpr xt) nextRow bp (mem_union_right _ ((mem_missing ..).mpr ((fix p).mpr xp)))
  exact ⟨u,(off p pa t u).mp col,high⟩

theorem second_row_missing {x y z t : V} (nv : 7≤Fintype.card V) (nd : 13≤D)
    (hole : Hole c x y) (nc : ¬G.lineGraph.Colorable D) (maxD : G.maxDegree≤D)
    {q : ℝ} (small : (G.degree x:ℝ)+q≤D) {a b p : Fin D}
    (xz : c.col x z=some a) (sel : a∈badColours c q y)
    (xt : c.col x t=some b) (ba : b≠a) (bad : b∈badColours c q z) (xp : c.IsFree x p) :
    ∃ u, c.col t u=some p ∧ q≤G.degree u := by
  classical
  rcases (mem_filter.mp sel).2 with ya|⟨w,yw,low⟩
  · exact second_after_missing c nv nd hole nc maxD small xz ya xt ba bad xp
  have noB : b∉badColours c q y ∪ missing c x := by
    intro inside
    obtain ⟨u,col,high⟩ := high_edge_in_selected_row c nv nd hole nc maxD small xz sel ba.symm inside
    exact not_lt_of_ge high ((bad_iff c q z b).mp bad u col)
  have smallW : G.degree x+G.degree w<D := by
    exact_mod_cast (show (G.degree x:ℝ)+G.degree w<D by linarith)
  have two := common_missing c hole smallW
  obtain ⟨d₁,d₂,s₁,s₂,sep⟩ := one_lt_card_iff.mp (show 1<(missing c x ∩ missing c w).card by omega)
  obtain ⟨d,spare,pd⟩ : ∃ d∈missing c x ∩ missing c w, p≠d := by
    by_cases eq : p=d₁
    · exact ⟨d₂,s₂,eq ▸ sep⟩
    · exact ⟨d₁,s₁,eq⟩
  obtain ⟨xd,wd⟩ := mem_inter.mp spare
  have cardY := missing_exact_at c (hole.reverse c)
  have degreeY := (G.degree_le_maxDegree y).trans maxD
  obtain ⟨h,hy⟩ := card_pos.mp (show 0<(missing c y).card by omega)
  have freeH := (mem_missing ..).mp hy
  have pa : p≠a := fun eq => xp z (eq ▸ xz)
  have ph : p≠h := by
    intro eq
    exact center_tip_disjoint hole nc (first_tip hole) xp (eq ▸ freeH)
  have ad : a≠d := fun eq => (mem_missing ..).mp xd z (eq ▸ xz)
  have bd : b≠d := fun eq => noB (mem_union_right _ (eq ▸ xd))
  have bh : b≠h := by
    intro eq
    exact noB (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,Or.inl (eq ▸ freeH)⟩))
  obtain ⟨f,hf,_,ya,fix,_,_,other⟩ :=
    low_switch c hole nc low yw freeH ((mem_missing ..).mp xd) ((mem_missing ..).mp wd) ad
  have bad' := (bad_iff_of_colour c (fun v => other z v b ba bh bd)).mpr bad
  have xp' : f.IsFree x p := fun v col => xp v ((fix v).symm.trans col)
  obtain ⟨u,col,high⟩ := second_after_missing f nv nd hf nc maxD small
    ((fix z).trans xz) ya ((fix t).trans xt) ba bad' xp'
  exact ⟨u,(other t u p pa ph pd).mp col,high⟩

end Overfull.CaoChen
