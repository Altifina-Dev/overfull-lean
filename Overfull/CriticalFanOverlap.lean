import Overfull.CriticalFanDefects

/-! How many colours missing at one end of the deleted edge can lead
to a low-degree vertex at its other end. -/
namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} (c : PEC G (Fin D))

theorem bad_missing_overlap {x y : V} (hole : Hole c y x)
    (notcolor : ¬G.lineGraph.Colorable D) (maxdeg : G.maxDegree≤D) (e : ℝ) :
    (((badColours c ((1-e)*D) y) ∩ missing c x).card:ℝ)*e≤1 := by
  classical
  let q := (1-e)*D
  let T := badColours c q y ∩ missing c x
  have used : T⊆(missing c y)ᶜ := by
    intro b hb
    exact mem_compl.mpr fun hy => center_tip_disjoint hole notcolor (first_tip hole)
      ((mem_missing ..).mp hy) ((mem_missing ..).mp (mem_inter.mp hb).2)
  let f : ↥T ↪ V := (Function.Embedding.subtypeMap (Function.Embedding.refl _) used).trans (neighborColor c y)
  have ce (b : ↥T) : c.col y (f b)=some b.val := neighborColor_eq c y _
  let S := univ.map f
  have step (b : ↥T) : Tip c y x (f b) ∧ (G.degree (f b):ℝ) < q := by
    have miss := (mem_missing ..).mp (mem_inter.mp b.property).2
    refine ⟨(first_tip hole).next miss (ce b),?_⟩
    obtain h|⟨w,edge,low⟩ := (mem_filter.mp (mem_inter.mp b.property).1).2
    · exact (h (f b) (ce b)).elim
    · rwa [c.col_proper (ce b) edge]
  have bound := low_fan_tips c hole notcolor maxdeg S e
    (by rintro z hz; obtain ⟨b,_,rfl⟩ := mem_map.mp hz; exact (step b).1)
    (by rintro z hz; obtain ⟨b,_,rfl⟩ := mem_map.mp hz; exact (step b).2.le)
  have dp : 0<D := (hole.1.degree_pos_left.trans_le (G.degree_le_maxDegree _)).trans_le maxdeg
  simp only [S,card_map,card_univ,Fintype.card_coe] at bound
  change (T.card:ℝ)*e≤1
  by_contra! wrong
  have h := mul_lt_mul_of_pos_right wrong (show (0:ℝ)<D by exact_mod_cast dp)
  nlinarith only [h,bound]

end Overfull.CaoChen
