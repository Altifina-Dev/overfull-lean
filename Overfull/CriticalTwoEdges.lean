import Overfull.CriticalHoleShift
import Overfull.CriticalSwitch

namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} (c : PEC G (Fin D))

/-- First case of the two-edge assertion: the first colour is missing
at y and the second at x. Moving the hole gives the degree bound in the
original graph for the unique endpoint reached by the two colours. -/
theorem two_edges_from_missing {x y z : V} (hole : Hole c x y)
    (nc : ¬G.lineGraph.Colorable D) (maximum : G.maxDegree≤D) {a b : Fin D}
    (edge : c.col x z=some a) (freeA : c.IsFree y a) (freeB : c.IsFree x b) :
    ∃ w, c.col z w=some b ∧ D+2≤G.degree x+G.degree w := by
  obtain ⟨f,hf,_,off,fx,_,_⟩ := shift_hole hole edge freeA
  obtain ⟨g,gp⟩ := high_neighbors (hf.reverse f) nc maximum
  let m : ↥(missing f x) := ⟨b,(mem_missing ..).mpr ((fx b).mpr freeB)⟩
  obtain ⟨h,wne,bound⟩ := gp m
  have zx := (c.col_adj edge).ne.symm
  have zy : z≠y := fun eq => by rw [eq,hole.2.1] at edge; contradiction
  have sep₁ : s(z,g m)≠s(x,y) := fun hh => (Sym2.eq_iff.mp hh).elim (fun k => zx k.1) (fun k => zy k.1)
  have sep₂ : s(z,g m)≠s(x,z) := fun hh => (Sym2.eq_iff.mp hh).elim (fun k => zx k.1) (fun k => wne k.2)
  exact ⟨g m,(off _ _ sep₁ sep₂).symm.trans h,bound⟩

/-- If the second colour is missing at y, switch outside the critical
chain. A low endpoint would have a colour missing also at x, so the
switch turns its original two-edge walk into the preceding case. -/
theorem two_edges_other_free {x y z : V} (hole : Hole c x y)
    (nc : ¬G.lineGraph.Colorable D) (maximum : G.maxDegree≤D) {a b : Fin D}
    (edge : c.col x z=some a) (freeA : c.IsFree y a) (freeB : c.IsFree y b) (ab : a≠b)
    {q : ℝ} (dx : (G.degree x:ℝ)+q≤D) :
    ∃ w, c.col z w=some b ∧ q≤G.degree w := by
  classical
  have someX : (missing c x).Nonempty := by
    have count := hole.endpoint c
    have high := (G.degree_le_maxDegree x).trans maximum
    exact card_pos.mp (by omega)
  have zx := (c.col_adj edge).ne.symm
  have zy : z≠y := fun h => by rw [h,hole.2.1] at edge; contradiction
  have contradiction_on (v : V) (vx : v≠x) (vy : v≠y)
      (claims : (v=z ∧ c.IsFree z b) ∨ (c.col z v=some b ∧ (G.degree v:ℝ)<q))
      (d : Fin D) (xd : c.IsFree x d) (vd : c.IsFree v d ∨ c.IsFree v b) : False := by
    let f := outside c d b x
    have xx : (c.kempeGraph d b).Reachable x x := SimpleGraph.Reachable.refl _
    have yreach := linked hole nc (first_tip hole) xd freeB
    have vz := linked_excludes hole nc xd freeB vx vy vd
    have zz : ¬(c.kempeGraph d b).Reachable x z := by
      rcases claims with ⟨rfl,_⟩|⟨col,_⟩
      · exact vz
      · exact fun path => vz (path.trans (PEC.kempeGraph_adj_of_col (a:=d) (Or.inr col)).reachable)
    have freeA' : f.IsFree y a := (outside_free_on yreach a).mpr freeA
    have freeD' : f.IsFree x d := (outside_free_on xx d).mpr xd
    have edge' : f.col x z=some a := (outside_on x xx).trans edge
    obtain ⟨w,col,high⟩ := two_edges_from_missing f (hole.outside d b x) nc maximum edge' freeA' freeD'
    have orig : c.col z w=some b := by
      change (outside c d b x).col z w=some d at col
      rw [outside_off x zz] at col
      cases hw : c.col z w with
      | none => simp [hw] at col
      | some t =>
        rw [hw] at col
        have v' : Equiv.swap d b t=d := Option.some.inj col
        have t' := congrArg (Equiv.swap d b) v'
        simpa using t'
    rcases claims with ⟨_,absent⟩|⟨same,low⟩
    · exact absent w orig
    · have equal := c.col_proper orig same
      have g : (D:ℝ)+2≤G.degree x+G.degree w := by exact_mod_cast high
      rw [equal] at g
      linarith
  by_cases miss : c.IsFree z b
  · obtain ⟨d,hd⟩ := someX
    exact (contradiction_on z zx zy (Or.inl ⟨rfl,miss⟩) d ((mem_missing ..).mp hd) (Or.inr miss)).elim
  · obtain ⟨v,hv⟩ := not_forall.mp miss
    have col := not_not.mp hv
    refine ⟨v,col,?_⟩
    by_contra! sm
    have vx : v≠x := fun eq => by rw [eq,c.col_symm z x,edge] at col; exact ab (Option.some.inj col)
    have vy : v≠y := fun eq => by rw [eq,c.col_symm z y] at col; exact freeB z col
    have degrees : G.degree x+G.degree v<D := by
      have dd : (G.degree x:ℝ)+G.degree v<D := by linarith
      exact_mod_cast dd
    obtain ⟨d,hd⟩ := card_pos.mp (show 0<(missing c x ∩ missing c v).card from (by omega : 0<2).trans_le (common_missing c hole degrees))
    exact contradiction_on v vx vy (Or.inr ⟨col,sm⟩) d ((mem_missing ..).mp (mem_inter.mp hd).1)
      (Or.inl ((mem_missing ..).mp (mem_inter.mp hd).2))

end Overfull.CaoChen
