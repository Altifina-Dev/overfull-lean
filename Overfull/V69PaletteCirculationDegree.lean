import Overfull.V69PaletteCirculationCopies

/-! Padding and repeated use in the fixed family multiply the number of
raw incidences at a vertex by at most `4(k+1)`. -/

namespace Overfull.V69.Palette.Circulation
open Finset
open scoped Classical

variable {E I X : Type*} [Fintype I] [DecidableEq X] (F : Frame E I X)

namespace Frame

private noncomputable def indexEquiv : E ⊕ F.Priv ≃ I × Fin 3 where
  toFun := Sum.elim F.origin Subtype.val
  invFun q := match h : F.old q with
    | some e => .inl e
    | none => .inr ⟨q,h⟩
  left_inv p := by
    rcases p with e | ⟨q,h⟩
    · dsimp only [Sum.elim]
      split
      · rename_i e' eq
        exact congrArg Sum.inl (Option.some.inj (eq.symm.trans ((F.old_iff (F.origin e) e).mpr rfl)))
      · rename_i eq
        rw [(F.old_iff (F.origin e) e).mpr rfl] at eq
        contradiction
    · dsimp only [Sum.elim]
      split
      · rename_i _ eq; rw [h] at eq; contradiction
      · rfl
  right_inv q := by
    dsimp only
    split
    · rename_i e eq
      exact (F.old_iff q e).mp eq
    · rfl

variable [Fintype E] [Fintype X]

def touches (x : X) (p : X × X) : Prop := p.1=x ∨ p.2=x

noncomputable def rawDegree (x : X) :=
  (univ.filter (fun q : I × Fin 3 => touches x (F.endAt q))).card

omit [DecidableEq X] [Fintype X] in
private theorem pieces (x : X) :
    (univ.filter (fun e => touches x (F.endAt (F.origin e)))).card +
      (univ.filter (fun p : F.Priv => touches x (F.privateEnds p))).card = F.rawDegree x := by
  simp only [rawDegree,card_filter]
  rw [←F.indexEquiv.sum_comp (fun q => if touches x (F.endAt q) then 1 else 0),Fintype.sum_sum_type]
  rfl

omit [Fintype E] [Fintype X] in
private theorem bucket_total (l : Sym2 X) :
    (bucket (key F.privateEnds) (backwards F.privateEnds) l false).card +
      (bucket (key F.privateEnds) (backwards F.privateEnds) l true).card =
      (univ.filter (fun p => key F.privateEnds p=l)).card := by
  have H := sum_card_fiberwise_eq_card_filter
    (univ.filter (fun p => key F.privateEnds p=l)) (univ : Finset Bool) (backwards F.privateEnds)
  simpa [bucket,filter_filter,Fintype.sum_bool,add_comm] using H

omit [Fintype E] in
private theorem privateCount (x : X) :
    ∑ l : Sym2 X, (if touches x l.out then (univ.filter (fun p => key F.privateEnds p=l)).card else 0) =
      (univ.filter (fun p : F.Priv => touches x (F.privateEnds p))).card := by
  have H := sum_card_fiberwise_eq_card_filter (univ : Finset F.Priv)
    (univ.filter (fun l : Sym2 X => touches x l.out)) (key F.privateEnds)
  rw [sum_filter] at H
  rw [H]
  congr 1
  apply filter_congr; intro p _
  simp only [mem_filter,mem_univ,true_and]
  have d := direction F.privateEnds p
  cases b : backwards F.privateEnds p <;> rw [b] at d
  · rw [←d]; rfl
  · rw [←d]; exact or_comm

omit [Fintype E] in
private theorem auxDegrees (x : X) :
    (univ.filter (fun a : AuxCopies F.span => touches x (F.arcEnds (.inr a)))).card ≤
      4*(univ.filter (fun p : F.Priv => touches x (F.privateEnds p))).card := by
  rw [←F.privateCount x,Finset.mul_sum,card_filter,Fintype.sum_sigma]
  apply sum_le_sum; intro l _
  have cond (z : Ports (F.span l)) : touches x (F.arcEnds (.inr ⟨l,z⟩)) ↔ touches x l.out := by
    cases z
    · rfl
    · exact or_comm
  simp only [cond]
  by_cases hit : touches x l.out
  · simp only [ite_eq_left hit,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    have eq := F.bucket_total l
    change 2*max _ _ + 2*max _ _ ≤ _
    omega
  · simp [hit]

theorem arc_degree (x : X) :
    (univ.filter (fun e : F.Arc => touches x (F.arcEnds e))).card ≤ 4*F.rawDegree x := by
  have split : (univ.filter (fun e : F.Arc => touches x (F.arcEnds e))).card =
      (univ.filter (fun e => touches x (F.endAt (F.origin e)))).card +
      (univ.filter (fun a : AuxCopies F.span => touches x (F.arcEnds (.inr a)))).card := by
    simp only [card_filter,Fintype.sum_sum_type]; rfl
  have p := F.pieces x
  have aux := F.auxDegrees x
  omega

variable {k : ℕ} (Q : ∀ l, Templates k (F.span l))

theorem listed_degree (x : X) :
    ∑ m, (univ.filter (fun e : F.Arc =>
      e ∈ family F.span Q F.owner m ∧ touches x (F.arcEnds e))).card ≤
      4*(k+1)*F.rawDegree x := by
  let S := univ.filter (fun e : F.Arc => touches x (F.arcEnds e))
  have single (e : F.Arc) : (∑ m, if e ∈ family F.span Q F.owner m ∧ touches x (F.arcEnds e) then 1 else 0) ≤
      if e ∈ S then k+1 else 0 := by
    by_cases h : touches x (F.arcEnds e)
    · simpa only [h,and_true,S,mem_filter,mem_univ,true_and,ite_true,←card_filter] using
        (frequency F.span Q F.owner e)
    · simp [S,h]
  simp only [card_filter]
  rw [sum_comm]
  apply (sum_le_sum (fun e _ => single e)).trans
  calc
    _ = S.card*(k+1) := by simp
    _ ≤ (4*F.rawDegree x)*(k+1) := Nat.mul_le_mul_right _ (F.arc_degree x)
    _ = _ := by ring

end Frame
end Overfull.V69.Palette.Circulation
