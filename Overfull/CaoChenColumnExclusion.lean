import Overfull.CaoChenColumnPrepare
import Overfull.CaoChenColumnTransfer

/-! A common bad column on many selected rows yields a marked endpoint
outside the component that changes the color at the center. -/
namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing
open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {c : PEC G (Fin D)} {x y : V} {b : Fin D}

theorem exclude_column (R : ColumnRows I c x y b) (hole : Hole c x y)
    (nc : ¬G.lineGraph.Colorable D) (hd : G.maxDegree≤D) (p m : ℕ)
    (mp : 0<m) (ratio : D≤p*m) (rows : 12*p+8≤Fintype.card I)
    (xsize : 17*Fintype.card I+1<(missing c x).card)
    (low : ∀ f : PEC G (Fin D), ∀ v∈R.marks, m+8+(17*Fintype.card I+1)≤(missing f v).card) :
    False := by
  classical
  obtain ⟨P⟩ := prepare_column R hole p m mp ratio xsize low
  let d := P.spare
  have td (i : I) : R.tone i≠d := by
    intro eq
    apply P.spare_out
    change d∈P.fixed
    rw [←eq]
    exact P.labels (mem_insert_of_mem (mem_image_of_mem R.tone (mem_univ i)))
  let A := P.rows.filter fun i => c.IsFree (R.row i) b
  by_cases many : 2<A.card
  · have info (i : I) (hi : i∈A) := P.retained P.f (.refl ..) i (mem_filter.mp hi).1
    have bound := two_hits (c:=P.f) (a:=b) (b:=d) R.row A x (fun i hi => (info i hi).2.2.1 (mem_filter.mp hi).2)
    obtain ⟨i,hi,off⟩ : ∃ i∈A, ¬(P.f.kempeGraph b d).Reachable x (R.row i) := by
      by_contra! all
      rw [filter_eq_self.mpr all] at bound
      omega
    exact row_off_root_impossible P.f P.hole nc hd (info i hi).1 (R.diff i) (td i) P.spare_free
      (info i hi).2.1 (Or.inl ⟨(info i hi).2.2.1 (mem_filter.mp hi).2,off⟩)
  let U := P.rows \ A
  have data {i} (hi : i∈U) : i∈P.rows ∧ ¬c.IsFree (R.row i) b := by
    obtain ⟨mem,off⟩ := mem_sdiff.mp hi
    exact ⟨mem,fun free => off (mem_filter.mpr ⟨mem,free⟩)⟩
  let W := U.image R.tip
  have wcard : W.card=U.card := card_image_of_injOn (by
    intro i hi j hj eq
    have ei := (c.col_symm ..).trans ((R.fromRow i).resolve_left (data hi).2)
    have ej := (c.col_symm ..).trans ((R.fromRow j).resolve_left (data hj).2)
    rw [eq] at ei
    exact R.row.injective (c.col_proper ei ej))
  have sum := card_sdiff_add_card_eq_card (filter_subset (fun i => c.IsFree (R.row i) b) P.rows)
  change U.card+A.card=P.rows.card at sum
  have wbig : 8*p+1≤W.card-3 := by have total := P.count; omega
  have room : (2*(3+1))*D<(W.card-3)*m := by
    have lo := Nat.mul_le_mul_right m wbig
    have up := Nat.mul_le_mul_left 8 ratio
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at lo
    omega
  obtain ⟨g,gh,gg,three⟩ := normalize_one_mark P.f P.hole P.fixed d P.spare_out W 3 m room (by
    intro h w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    have old := low h _ (R.tip_mem i)
    have cap := P.bounded
    omega)
  let T := W.filter (fun v => d∈missing g v)
  obtain ⟨v,vt,apart⟩ := avoid_marked_components g (a:=d) (b:=b) T {x}
    (fun v hv => (mem_missing ..).mp (mem_filter.mp hv).2) (by
      have got : 3≤T.card := by simpa only [T] using three
      simp only [card_singleton,Nat.mul_one]
      omega)
  have falseReach := apart x (mem_singleton_self x)
  have swapGraph : g.kempeGraph b d=g.kempeGraph d b := by
    ext s t
    change (_ ∧ (_ ∨ _)) ↔ (_ ∧ (_ ∨ _))
    tauto
  have away : ¬(g.kempeGraph b d).Reachable x v := by rw [swapGraph]; exact fun h => falseReach h.symm
  obtain ⟨i,iu,eq⟩ := mem_image.mp (mem_filter.mp vt).1
  obtain ⟨edge,side,_,tip⟩ := P.retained g gg i (data iu).1
  obtain ⟨col,rich⟩ := tip (data iu).2
  have free : g.IsFree x d := fun w use => P.spare_free w ((gg.center w).symm.trans use)
  exact row_off_root_impossible g gh nc hd edge (R.diff i) (td i) free side
    (Or.inr ⟨R.tip i,col,rich,fun h => away (eq ▸ h)⟩)

end Overfull.CaoChen
