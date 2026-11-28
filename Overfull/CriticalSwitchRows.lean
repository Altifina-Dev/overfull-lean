import Overfull.CriticalSwitch

/-! The additional row information in a switch at a low neighbour. -/

namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} (c : PEC G (Fin D))

/-- Off the recoloured edge, each vertex sees its entire row either
unchanged or with the same two colours interchanged. -/
theorem low_switch_rows {x y w : V} (hole : Hole c x y) (nc : ¬G.lineGraph.Colorable D)
    {q : ℝ} (low : (G.degree w:ℝ)<q) {a b h : Fin D}
    (yw : c.col y w=some a) (yb : c.IsFree y b) (xh : c.IsFree x h) (wh : c.IsFree w h) :
    ∃ f : PEC G (Fin D), Hole f x y ∧ f.IsFree y a ∧
      (∀ v, f.col x v=c.col x v) ∧ badColours f q y=badColours c q y ∧
      (∀ z, z≠y → z≠w →
        (∀ v, f.col z v=c.col z v) ∨
        (∀ v, f.col z v=(c.col z v).map (Equiv.swap h b))) ∧
      ∀ i, i≠h → i≠b → ∀ u v,
        (f.col u v=some i → c.col u v=some i) ∧
        (i≠a → c.col u v=some i → f.col u v=some i) := by
  classical
  have wx : w≠x := fun hw => by rw [hw,c.col_symm y x,hole.2.1] at yw; contradiction
  have wy := (c.col_adj yw).ne.symm
  let t := outside c h b x
  have xr : (c.kempeGraph h b).Reachable x x := SimpleGraph.Reachable.refl _
  have yr := linked hole nc (first_tip hole) xh yb
  have wr := linked_excludes hole nc xh yb wx wy (Or.inl wh)
  have ty : t.IsFree y b := (outside_free_on yr b).mpr yb
  have tw : t.IsFree w b := (outside_free_off wr b).mpr (by simpa using wh)
  let f := t.setEdge b (c.col_adj yw) ty tw
  have paint : f.col y w=some b := PEC.updFun_left _
  have yv (v : V) (vw : v≠w) : f.col y v=c.col y v := by
    change PEC.updFun _ y w _ y v=c.col y v
    rw [PEC.updFun_of_ne _ (by tauto)]
    exact outside_on x yr
  have xv (v : V) : f.col x v=c.col x v :=
    (t.setEdge_col_of_ne_left _ _ _ _ hole.1.ne wx.symm v).trans (outside_on x xr)
  have old := hole.outside h b x
  have hf : Hole f x y := ⟨hole.1,(xv y).trans hole.2.1,fun u v adj diff =>
    t.extends_setEdge _ _ _ _ u v (old.2.2 _ _ adj diff)⟩
  refine ⟨f,hf,?_,xv,?_,?_,?_⟩
  · intro v col
    by_cases same : v=w
    · subst v
      exact yb w ((Option.some.inj (paint.symm.trans col)) ▸ yw)
    · exact same (c.col_proper ((yv v same).symm.trans col) yw)
  · ext i
    simp only [bad_iff]
    constructor <;> intro high v cv <;> by_cases eq : v=w
    · exact eq ▸ low
    · exact high v ((yv v eq).trans cv)
    · exact eq ▸ low
    · exact high v ((yv v eq).symm.trans cv)
  · intro z zy zw
    have unchanged (v : V) : f.col z v=t.col z v :=
      t.setEdge_col_of_ne_left _ _ _ _ zy zw v
    by_cases reach : (c.kempeGraph h b).Reachable x z
    · exact Or.inl (fun v => (unchanged v).trans (outside_on x reach))
    · exact Or.inr (fun v => (unchanged v).trans (outside_off x reach))
  · intro i ih ib u v
    have orig : t.col u v=some i ↔ c.col u v=some i := by
      by_cases path : (c.kempeGraph h b).Reachable x u
      · rw [show t.col u v=c.col u v from outside_on x path]
      · rw [show t.col u v=(c.col u v).map (Equiv.swap h b) from outside_off x path]
        cases old : c.col u v with
        | none => simp
        | some j =>
          simp only [Option.map_some,Option.some.injEq]
          rw [Equiv.swap_apply_eq_iff,Equiv.swap_apply_of_ne_of_ne ih ib]
    by_cases touched : (u=y ∧ v=w) ∨ (u=w ∧ v=y)
    · rcases touched with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp [paint,yw,ib.symm,ne_comm]
      · rw [f.col_symm,c.col_symm]
        simp [paint,yw,ib.symm,ne_comm]
    · have same : f.col u v=t.col u v := PEC.updFun_of_ne _ touched
      rw [same]
      exact ⟨orig.mp,fun _ => orig.mpr⟩

end Overfull.CaoChen
