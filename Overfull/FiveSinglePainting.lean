import Overfull.FivePieceTypes

/-! Step 5 for zero or one auxiliary type on the native circuit index
set. Its entire type bank is preassigned without changing the indices. -/

namespace Overfull.ColorCircuits

open Finset ContractCircuit
open scoped Classical

variable {V P E I C : Type} [Fintype I] [Fintype C] [Fintype V]

private noncomputable def splitIndex (S : Finset I) : (S ⊕ (Sᶜ : Finset I)) ≃ I where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun i := if h : i∈S then .inl ⟨i,h⟩ else .inr ⟨i,mem_compl.mpr h⟩
  left_inv j := by
    rcases j with i|i
    · simp [i.property]
    · simp [mem_compl.mp i.property]
  right_inv i := by by_cases h : i∈S <;> simp [h]

theorem paint_prescribed (A : System V P E) (real : Finset E) (cs : I→Circuit A)
    (S : Finset I) (preset : S ↪ C) (cover : ∀ e∈real,∃ i,e∈(cs i).edges)
    (unique : ∀ i j e,e∈(cs i).edges → e∈(cs j).edges → i=j)
    (five : Fintype.card V≤5) (b : ℕ) (degree : ∀ p,(real.filter (Hits A p)).card≤b)
    (room : 10*b<Fintype.card C) :
    ∃ (paint : I→C) (col : real→C),Realizes A real cs paint col ∧ ∀ i : S,paint i.val=preset i := by
  classical
  let chart := splitIndex S
  obtain ⟨g,col,works,fixed⟩ := native_single A real (fun i=>cs (chart i)) preset
    (fun e he=>by obtain ⟨i,hi⟩ := cover e he; exact ⟨chart.symm i,by simpa using hi⟩)
    (fun i j e a b=>chart.injective (unique _ _ e a b)) five b degree room
  refine ⟨g ∘ chart.symm,col,⟨?_,works.2⟩,?_⟩
  · intro i e hit
    exact works.1 (chart.symm i) e (by simpa using hit)
  · intro i
    have eq : chart.symm i.val=Sum.inl i := chart.symm_apply_eq.mpr rfl
    exact (congrArg g eq).trans (fixed i)

theorem paint_one (A : System V P E) (real : Finset E) (cs : I→Circuit A)
    (S : Finset I) (count : S.card=Fintype.card C) (cover : ∀ e∈real,∃ i,e∈(cs i).edges)
    (unique : ∀ i j e,e∈(cs i).edges → e∈(cs j).edges → i=j)
    (five : Fintype.card V≤5) (b : ℕ) (degree : ∀ p,(real.filter (Hits A p)).card≤b)
    (room : 10*b<Fintype.card C) :
    ∃ (paint : I→C) (col : real→C),Realizes A real cs paint col ∧ Function.Bijective (fun i : S=>paint i.val) := by
  classical
  let order : S ≃ C := Fintype.equivOfCardEq (by simpa using count)
  obtain ⟨paint,col,works,values⟩ := paint_prescribed A real cs S order.toEmbedding cover unique five b degree room
  exact ⟨paint,col,works,(funext values : (fun i : S=>paint i.val)=order) ▸ order.bijective⟩

theorem paint_zero (A : System V P E) (real : Finset E) (cs : I→Circuit A)
    (cover : ∀ e∈real,∃ i,e∈(cs i).edges)
    (unique : ∀ i j e,e∈(cs i).edges → e∈(cs j).edges → i=j)
    (five : Fintype.card V≤5) (b : ℕ) (degree : ∀ p,(real.filter (Hits A p)).card≤b)
    (room : 10*b<Fintype.card C) :
    ∃ (paint : I→C) (col : real→C),Realizes A real cs paint col := by
  let preset : (∅ : Finset I) ↪ C := ⟨fun i=>False.elim (notMem_empty i.val i.property),
    fun i=>False.elim (notMem_empty i.val i.property)⟩
  obtain ⟨paint,col,works,_⟩ := paint_prescribed A real cs ∅ preset cover unique five b degree room
  exact ⟨paint,col,works⟩

end Overfull.ColorCircuits
