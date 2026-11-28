import Overfull.CaoChenNormalizeMarks
import Overfull.CaoChenColumnRows
import Overfull.CriticalRichRow

/-! Normalize the low witnesses, then freeze eight common missing colors
at every surviving witness before the second round of switches. -/
namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing
open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V] {D : ℕ} {G : SimpleGraph V}
    {c : PEC G (Fin D)} {x y : V} {b : Fin D}

structure PreparedColumn (R : ColumnRows I c x y b) (p : ℕ) where
  f : PEC G (Fin D)
  hole : Hole f x y
  fixed : Finset (Fin D)
  bounded : fixed.card≤17*Fintype.card I+1
  spare : Fin D
  spare_free : f.IsFree x spare
  spare_out : spare∉fixed
  labels : R.protected⊆fixed
  rows : Finset I
  count : Fintype.card I≤rows.card+4*p
  retained : ∀ g : PEC G (Fin D), Guard x fixed f g → ∀ i∈rows,
    g.col x (R.row i)=some (R.tone i) ∧ RichBad g x y (R.tone i) 8 ∧
      (c.IsFree (R.row i) b → g.IsFree (R.row i) b) ∧
      (¬c.IsFree (R.row i) b → g.col (R.row i) (R.tip i)=some b ∧ 8≤(missing g x ∩ missing g (R.tip i)).card)

theorem prepare_column (R : ColumnRows I c x y b) (hole : Hole c x y) (p m : ℕ)
    (mp : 0<m) (ratio : D≤p*m) (xsize : 17*Fintype.card I+1<(missing c x).card)
    (low : ∀ f : PEC G (Fin D), ∀ v∈R.marks, m+8+(17*Fintype.card I+1)≤(missing f v).card) :
    Nonempty (PreparedColumn R p) := by
  classical
  let B := missing c x
  have capT := R.mark_size
  have capC := R.protected_size
  obtain ⟨f,fh,fg,small⟩ := normalize_many_marks c hole R.protected B R.marks 8 m
    (by dsimp only [B]; omega) (fun g v hv => by have := low g v hv; omega)
  let S := R.marks.filter (fun v => (commonMarks f B v).card<8)
  change S.card*m≤2*D at small
  have exc : S.card≤2*p := by
    have upper : S.card*m≤(2*p)*m := small.trans (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 ratio)
    exact Nat.le_of_mul_le_mul_right upper mp
  obtain ⟨J,jcount,qual⟩ := R.good_rows S
  obtain ⟨E,spec⟩ := choose_marks f B 8
  let F := R.protected ∪ R.marks.biUnion E
  have sizeE := card_biUnion_le_card_mul R.marks E 8 (fun v _ => (spec v).2.trans_le (min_le_left ..))
  have size : F.card≤17*Fintype.card I+1 := by
    have h := card_union_le R.protected (R.marks.biUnion E)
    dsimp only [F]
    omega
  obtain ⟨d,dB,dF⟩ : ∃ d∈B,d∉F := by
    by_contra! sub
    have count := card_le_card sub
    change B.card>17*Fintype.card I+1 at xsize
    omega
  have Bf : missing f x=B := fg.missing_center
  have fsp := (mem_missing f x d).mp (by rwa [Bf])
  refine ⟨⟨f,fh,F,size,d,fsp,dF,subset_union_left,J,by omega,?_⟩⟩
  intro g gg
  have total : Guard x R.protected c g :=
    fg.trans ⟨gg.center,fun a ha => gg.colors a (mem_union_left _ ha)⟩
  have rich {v : V} (vT : v∈R.marks) (good : v∉S) : 8≤(missing g x ∩ missing g v).card := by
    have enough : 8≤(commonMarks f B v).card := le_of_not_gt (fun lo => good (mem_filter.mpr ⟨vT,lo⟩))
    have sub : E v⊆missing g x ∩ missing g v := by
      intro j hj
      have hF : j∈F := mem_union_right R.protected (mem_biUnion.mpr ⟨v,vT,hj⟩)
      obtain ⟨jx,jv⟩ := mem_inter.mp ((spec v).1 hj)
      exact mem_inter.mpr ⟨(mem_missing ..).mpr ((gg.free hF x).mpr ((mem_missing f x j).mp (by rwa [Bf]))),
        (mem_missing ..).mpr ((gg.free hF v).mpr ((mem_missing ..).mp jv))⟩
    calc
      8 = (E v).card := by rw [(spec v).2,min_eq_left enough]
      _ ≤ _ := card_le_card sub
  intro i hi
  have ac : R.tone i∈R.protected := mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
  have bc : b∈R.protected := mem_insert_self ..
  refine ⟨(total.center _).trans (R.edge i),?_,(total.free bc _).mpr,?_⟩
  · by_cases free : c.IsFree y (R.tone i)
    · exact Or.inl ((total.free ac _).mpr free)
    · exact Or.inr ⟨R.side i,(total.colors _ ac _ _).mpr ((R.fromY i).resolve_left free),
        rich (R.side_mem i) ((qual i hi).1.resolve_left free)⟩
  · intro used
    exact ⟨(total.colors _ bc _ _).mpr ((R.fromRow i).resolve_left used),
      rich (R.tip_mem i) ((qual i hi).2.resolve_left used)⟩

end Overfull.CaoChen
