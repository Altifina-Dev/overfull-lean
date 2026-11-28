import Overfull.CaoChenFans

/-! A recoloring certificate for the endpoint of an alternating path in
the shifted fork, as in Cao and Chen's Claim 5.10. -/
namespace Overfull.CaoChen
open SimpleGraph LeanPool.Vizing
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {D : ℕ}

/-- If an edge incident to the second hole endpoint can change to a third
color, the marked terminal is forced onto the indicated alternating chain. -/
theorem forced_terminal {c : PEC G (Fin D)} {z w t : V} {a b h : Fin D}
    (hole : Hole c z w) (notcolor : ¬G.lineGraph.Colorable D)
    (use : c.col w t=some b) (wa : c.IsFree z a) (wh : c.IsFree w h)
    (th : c.IsFree t h) (ha : h≠a) (hb : h≠b) : (c.kempeGraph a b).Reachable z t := by
  classical
  let d := c.setEdge h (c.col_adj use) wh th
  have zw := hole.1.ne
  have zt : z≠t := fun eq => by
    subst t
    rw [c.col_symm w z,hole.2.1] at use
    contradiction
  have h' : Hole d z w := ⟨hole.1,(c.setEdge_col_of_ne_left h (c.col_adj use) wh th zw zt w).trans hole.2.1,
    fun u v adj ne => c.extends_setEdge h (c.col_adj use) wh th u v (hole.2.2 u v adj ne)⟩
  have za : d.IsFree z a := (c.isFree_setEdge_of_ne h (c.col_adj use) wh th zw zt a).mpr wa
  have wb : d.IsFree w b := by
    intro v hit
    by_cases eq : v=t
    · subst v
      have same : d.col w t=some h := PEC.updFun_left ..
      exact hb (Option.some.inj (same.symm.trans hit))
    · have off : d.col w v=c.col w v := PEC.updFun_of_ne _ (by
        rintro (⟨_,e⟩|⟨e,_⟩)
        · exact eq e
        · exact (c.col_adj use).ne e)
      exact eq (c.col_proper (off.symm.trans hit) use)
  have sub : d.kempeGraph a b≤c.kempeGraph a b := by
    intro u v adj
    obtain ⟨old,tag⟩ := PEC.kempeGraph_adj.mp adj
    apply PEC.kempeGraph_adj.mpr
    refine ⟨old,?_⟩
    by_cases same : (u=w ∧ v=t) ∨ (u=t ∧ v=w)
    · have mark : d.col u v=some h := by
        rcases same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact PEC.updFun_left ..
        · exact PEC.updFun_right ..
      exact (tag.elim (fun e => ha (Option.some.inj (mark.symm.trans e)))
        (fun e => hb (Option.some.inj (mark.symm.trans e)))).elim
    · have off : d.col u v=c.col u v := PEC.updFun_of_ne _ same
      simpa only [off] using tag
  have r := linked h' notcolor (first_tip h') za wb
  exact (r.mono sub).trans (c.reachable_of_col (Reachable.refl w) (Or.inr use))

end Overfull.CaoChen
