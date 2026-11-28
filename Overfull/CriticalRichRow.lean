import Overfull.CriticalShiftTransfer
import Overfull.CriticalSwitchRows

/-! A colour may be made missing at the first fan tip if the edge
carrying it leads to a vertex sharing sufficiently many spare colours
with the centre. The same manoeuvre preserves a spare at the second tip. -/
namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} (c : PEC G (Fin D))

def RichBad (x u : V) (b : Fin D) (k : ℕ) : Prop :=
  c.IsFree u b ∨ ∃ v, c.col u v=some b ∧ k≤(missing c x ∩ missing c v).card

omit [DecidableRel G.Adj] in
private theorem rich_when_free {x y z : V} (hole : Hole c x y) (nc : ¬G.lineGraph.Colorable D)
    {a b : Fin D} (xz : c.col x z=some a) (ab : a≠b) (xb : c.IsFree x b) (ya : c.IsFree y a)
    (bad : c.IsFree z b ∨ ∃ v, c.col z v=some b ∧ ∃ j,c.IsFree x j ∧ c.IsFree v j) : False := by
  obtain ⟨f,hf,_,za,fix,off⟩ := shift_preserves_other c hole xz ya
  have rev := hf.reverse f
  have xfree := (fix b).mpr xb
  have base := first_tip rev
  rcases bad with miss|⟨v,zv,j,xj,vj⟩
  · exact center_tip_disjoint rev nc base
      ((missing_iff_of_colour c (off b ab.symm z)).mpr miss) xfree
  · have zv' := (off b ab.symm z v).mpr zv
    have xv : x≠v := fun eq => by subst v; rw [rev.2.1] at zv'; contradiction
    have ja : j≠a := fun eq => xj z (eq ▸ xz)
    exact tips_disjoint rev nc base (base.next xfree zv') xv za
      ((fix j).mpr xj) ((missing_iff_of_colour c (off j ja v)).mpr vj)

private theorem pick_outside {C : Type*} [DecidableEq C] (s t : Finset C) (h : t.card<s.card) :
    ∃ j∈s, j∉t := by
  by_contra! sub
  exact (not_le_of_gt h) (card_le_card sub)

theorem rich_rows_impossible {x y z : V} (hole : Hole c x y) (nc : ¬G.lineGraph.Colorable D)
    (maxD : G.maxDegree≤D) {a b : Fin D} (xz : c.col x z=some a) (ab : a≠b)
    (xb : c.IsFree x b) (richY : RichBad c x y a 4) (richZ : RichBad c x z b 5) : False := by
  classical
  rcases richY with free|⟨w,yw,roomW⟩
  · apply rich_when_free c hole nc xz ab xb free
    rcases richZ with bz|⟨v,zv,room⟩
    · exact Or.inl bz
    · obtain ⟨j,hj⟩ := card_pos.mp (show 0<(missing c x ∩ missing c v).card by omega)
      exact Or.inr ⟨v,zv,j,(mem_missing ..).mp (mem_inter.mp hj).1,(mem_missing ..).mp (mem_inter.mp hj).2⟩
  obtain ⟨d,hd,outD⟩ := pick_outside (missing c x ∩ missing c w) {b} (by simp; omega)
  have db : d≠b := by simpa using outD
  have dx := (mem_missing ..).mp (mem_inter.mp hd).1
  have dw := (mem_missing ..).mp (mem_inter.mp hd).2
  have cnt := missing_exact_at c (hole.reverse c)
  have degreeY := (G.degree_le_maxDegree y).trans maxD
  obtain ⟨h,mh⟩ := card_pos.mp (show 0<(missing c y).card by omega)
  have yh := (mem_missing ..).mp mh
  have bh : b≠h := fun eq => center_tip_disjoint hole nc (first_tip hole) xb (eq ▸ yh)
  have ad : a≠d := fun eq => dx z (eq ▸ xz)
  obtain ⟨f,hf,_,fa,fix,_,_,safe⟩ := low_switch c hole nc (lt_add_one (G.degree w:ℝ)) yw yh dx dw ad
  apply rich_when_free f hf nc ((fix z).trans xz) ab (fun v hv => xb v ((fix v).symm.trans hv)) fa
  have same (u v) := safe u v b ab.symm bh db.symm
  rcases richZ with bz|⟨v,zv,room⟩
  · exact Or.inl ((missing_iff_of_colour c (same z)).mpr bz)
  · let avoid : Finset (Fin D) := {a,h,d}
    have few : avoid.card≤3 := by
      have ha := card_insert_le a ({h,d} : Finset (Fin D))
      have hh := card_insert_le h ({d} : Finset (Fin D))
      simp only [card_singleton] at hh
      dsimp only [avoid]
      omega
    obtain ⟨j,hj,out⟩ := pick_outside (missing c x ∩ missing c v) avoid (by omega)
    have skip : j≠a ∧ j≠h ∧ j≠d := by simpa [avoid] using out
    obtain ⟨xj,vj⟩ := mem_inter.mp hj
    exact Or.inr ⟨v,(same z v).mpr zv,j,
      (fun w use => (mem_missing ..).mp xj w ((fix w).symm.trans use)),
      (missing_iff_of_colour c (fun w => safe v w j skip.1 skip.2.1 skip.2.2)).mpr ((mem_missing ..).mp vj)⟩

end Overfull.CaoChen
