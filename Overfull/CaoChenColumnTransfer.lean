import Overfull.CaoChenMarkedSwitch
import Overfull.CriticalRichRow

/-! Switch the common column color to a missing color at the center while a
chosen marked endpoint lies outside that component. -/
namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing
open scoped Classical
variable {V : Type} {D : ℕ} {G : SimpleGraph V} (c : PEC G (Fin D))

theorem overlap_after_swap (b d : Fin D) (r x v : V) :
    (missing c x ∩ missing c v).card ≤
      (missing (c.kempeSwap b d r) x ∩ missing (c.kempeSwap b d r) v).card+2 := by
  classical
  let F : Finset (Fin D) := {b,d}
  let T := missing c x ∩ missing c v
  have sub : T\F⊆missing (c.kempeSwap b d r) x ∩ missing (c.kempeSwap b d r) v := by
    intro a ha
    obtain ⟨h,out⟩ := mem_sdiff.mp ha
    have ab : a≠b := fun eq => out (mem_insert.mpr (Or.inl eq))
    have ad : a≠d := fun eq => out (mem_insert_of_mem (mem_singleton.mpr eq))
    have keep {u : V} (old : a∈missing c u) : a∈missing (c.kempeSwap b d r) u := (mem_missing ..).mpr
      (fun w use => (mem_missing ..).mp old w ((swap_fixed_color c ab ad r u w).mp use))
    exact mem_inter.mpr ⟨keep (mem_inter.mp h).1,keep (mem_inter.mp h).2⟩
  have add := card_sdiff_add_card_inter T F
  have used := card_le_card (inter_subset_right (s₁:=T) (s₂:=F))
  have n : F.card≤2 := by simpa [F] using card_insert_le b ({d} : Finset (Fin D))
  have cut := card_le_card sub
  change T.card≤_
  omega

theorem row_off_root_impossible [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {x y z : V}
    (hole : Hole c x y) (nc : ¬G.lineGraph.Colorable D) (hd : G.maxDegree≤D) {a b d : Fin D}
    (edge : c.col x z=some a) (ab : a≠b) (ad : a≠d) (xd : c.IsFree x d) (side : RichBad c x y a 8)
    (tip : (c.IsFree z b ∧ ¬(c.kempeGraph b d).Reachable x z) ∨
      ∃ v, c.col z v=some b ∧ 8≤(missing c x ∩ missing c v).card ∧ ¬(c.kempeGraph b d).Reachable x v) :
    False := by
  classical
  let f := c.kempeSwap b d x
  have base : f.col x z=some a := (swap_fixed_color c ab ad x x z).mpr edge
  have xb : f.IsFree x b := (c.isFree_kempeSwap_of_reachable b d (Reachable.refl x) b).mpr (by simpa using xd)
  have sy : RichBad f x y a 4 := by
    rcases side with free|⟨w,old,room⟩
    · exact Or.inl (fun u hit => free u ((swap_fixed_color c ab ad x y u).mp hit))
    · have loss := overlap_after_swap c b d x x w
      exact Or.inr ⟨w,(swap_fixed_color c ab ad x y w).mpr old,by dsimp only [f]; omega⟩
  apply rich_rows_impossible f (hole.swap b d x) nc hd base ab xb sy
  rcases tip with ⟨free,off⟩|⟨v,zv,room,off⟩
  · exact Or.inl ((c.isFree_kempeSwap_of_not_reachable b d off b).mpr free)
  · have zo : ¬(c.kempeGraph b d).Reachable x z := fun reach =>
      off (reach.trans (PEC.kempeGraph_adj_of_col (b:=d) (Or.inl zv)).reachable)
    have loss := overlap_after_swap c b d x x v
    exact Or.inr ⟨v,(swap_off x zo).trans zv,by dsimp only [f]; omega⟩

end Overfull.CaoChen
