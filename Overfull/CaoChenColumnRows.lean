import Overfull.CaoChenMarkedPotential
import Overfull.CriticalFirstColours

/-! Actual selected rows and the two low-vertex witnesses associated with
a common color in their deleted rows. -/
namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing
open scoped Classical
variable {I V : Type} {G : SimpleGraph V} {D : ℕ} {c : PEC G (Fin D)} {x y : V} {b : Fin D}

structure ColumnRows (I : Type) (c : PEC G (Fin D)) (x y : V) (b : Fin D) where
  row : I ↪ V
  tone : I → Fin D
  edge : ∀ i, c.col x (row i)=some (tone i)
  diff : ∀ i, tone i≠b
  side : I → V
  tip : I → V
  fromY : ∀ i, c.IsFree y (tone i) ∨ c.col y (side i)=some (tone i)
  fromRow : ∀ i, c.IsFree (row i) b ∨ c.col (row i) (tip i)=some b

theorem selected_column [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (q : ℝ) (Z : Finset V)
    (selected : Z⊆selectedRows c q x y) (common : ∀ z∈Z, b∈otherBad c q x z)
    (low : (G.degree x:ℝ)<q) :
    ∃ R : ColumnRows (↥Z) c x y b, (∀ i, R.row i=i.val) ∧
      (∀ i, (G.degree (R.side i):ℝ)<q) ∧ ∀ i, (G.degree (R.tip i):ℝ)<q := by
  classical
  have rows (i : ↥Z) : ∃ a, a∈badColours c q y ∧ c.col x i.val=some a := (mem_filter.mp (selected i.property)).2
  choose a assigned edge using rows
  have data (u : V) (d : Fin D) (h : d∈badColours c q u) :
      ∃ w, (G.degree w:ℝ)<q ∧ (c.IsFree u d ∨ c.col u w=some d) := by
    rcases (mem_filter.mp h).2 with free|⟨w,col,small⟩
    · exact ⟨x,low,Or.inl free⟩
    · exact ⟨w,small,Or.inr col⟩
  choose side smallY sideCol using fun i => data y (a i) (assigned i)
  choose tip smallT tipCol using fun i : ↥Z => data i.val b (mem_filter.mp (common i.val i.property)).1
  let R : ColumnRows (↥Z) c x y b :=
    ⟨⟨Subtype.val,Subtype.val_injective⟩,a,edge,
     fun i eq => (mem_filter.mp (common i.val i.property)).2 ((edge i).trans (congrArg some eq)),
     side,tip,sideCol,tipCol⟩
  exact ⟨R,fun _ => rfl,smallY,smallT⟩

variable [Fintype I] (R : ColumnRows I c x y b)

noncomputable def ColumnRows.marks := univ.image R.side ∪ univ.image R.tip
noncomputable def ColumnRows.protected := insert b (univ.image R.tone)

theorem ColumnRows.mark_size : R.marks.card≤2*Fintype.card I := by
  have one := card_image_le (f:=R.side) (s:=univ)
  have two := card_image_le (f:=R.tip) (s:=univ)
  simp only [card_univ] at one two
  exact (card_union_le ..).trans (by omega)

theorem ColumnRows.protected_size : R.protected.card≤Fintype.card I+1 :=
  (card_insert_le ..).trans (Nat.add_le_add_right (by simpa using card_image_le (f:=R.tone) (s:=univ)) 1)

theorem ColumnRows.side_mem (i : I) : R.side i∈R.marks :=
  mem_union_left _ (mem_image_of_mem _ (mem_univ i))

theorem ColumnRows.tip_mem (i : I) : R.tip i∈R.marks :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ i))

theorem ColumnRows.good_rows (S : Finset V) :
    ∃ J : Finset I, Fintype.card I≤J.card+2*S.card ∧
      ∀ i∈J, (c.IsFree y (R.tone i) ∨ R.side i∉S) ∧ (c.IsFree (R.row i) b ∨ R.tip i∉S) := by
  classical
  let U := univ.filter fun i => ¬c.IsFree y (R.tone i) ∧ R.side i∈S
  let W := univ.filter fun i => ¬c.IsFree (R.row i) b ∧ R.tip i∈S
  have us : U.card≤S.card := card_le_card_of_injOn R.side
    (fun i hi => (mem_filter.mp hi).2.2) (by
      intro i hi j hj eq
      have ei := (R.fromY i).resolve_left (mem_filter.mp hi).2.1
      have ej := (R.fromY j).resolve_left (mem_filter.mp hj).2.1
      rw [eq] at ei
      have same := Option.some.inj (ei.symm.trans ej)
      exact R.row.injective (c.col_proper ((R.edge i).trans (congrArg some same)) (R.edge j)))
  have ws : W.card≤S.card := card_le_card_of_injOn R.tip
    (fun i hi => (mem_filter.mp hi).2.2) (by
      intro i hi j hj eq
      have ei := (c.col_symm ..).trans ((R.fromRow i).resolve_left (mem_filter.mp hi).2.1)
      have ej := (c.col_symm ..).trans ((R.fromRow j).resolve_left (mem_filter.mp hj).2.1)
      rw [eq] at ei
      exact R.row.injective (c.col_proper ei ej))
  refine ⟨(U ∪ W)ᶜ,?_,?_⟩
  · rw [card_compl]
    have both := card_union_le U W
    omega
  · intro i hi
    have off := mem_compl.mp hi
    constructor
    · by_contra! bad
      exact off (mem_union_left W (mem_filter.mpr ⟨mem_univ i,bad⟩))
    · by_contra! bad
      exact off (mem_union_right U (mem_filter.mpr ⟨mem_univ i,bad⟩))

end Overfull.CaoChen
