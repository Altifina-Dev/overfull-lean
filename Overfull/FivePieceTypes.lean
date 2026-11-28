import Overfull.ColorCircuits

/-! The four circuit classes for two auxiliary edge types are
constructed from the two finite sets of circuits using these types. -/

namespace Overfull.ColorCircuits

open Finset
open scoped Classical

variable {I : Type*} [Fintype I] [DecidableEq I] (S T : Finset I)

abbrev Classification := Pieces (S∩T : Finset I) (S\T : Finset I) (T\S : Finset I) ((S∪T)ᶜ : Finset I)

def unpack : Classification S T→I :=
  Sum.elim (Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val) Subtype.val

noncomputable def classify (i : I) : Classification S T := by
  classical
  exact if s : i∈S then
    if t : i∈T then firstType (.inl ⟨i,mem_inter.mpr ⟨s,t⟩⟩)
    else firstType (.inr ⟨i,mem_sdiff.mpr ⟨s,t⟩⟩)
  else if t : i∈T then secondType (.inr ⟨i,mem_sdiff.mpr ⟨t,s⟩⟩)
    else .inr ⟨i,mem_compl.mpr (fun h=> (mem_union.mp h).elim s t)⟩

noncomputable def partitionEquiv : Classification S T ≃ I where
  toFun := unpack S T
  invFun := classify S T
  left_inv j := by
    rcases j with ((b|l)|r)|n
    · obtain ⟨s,t⟩ := mem_inter.mp b.property
      simp [unpack,classify,s,t,firstType]
    · obtain ⟨s,t⟩ := mem_sdiff.mp l.property
      simp [unpack,classify,s,t,firstType]
    · obtain ⟨t,s⟩ := mem_sdiff.mp r.property
      simp [unpack,classify,s,t,secondType]
    · have neither := mem_compl.mp n.property
      have s : n.val∉S := fun h=>neither (mem_union_left _ h)
      have t : n.val∉T := fun h=>neither (mem_union_right _ h)
      simp [unpack,classify,s,t]
  right_inv i := by
    by_cases s : i∈S <;> by_cases t : i∈T <;> simp [classify,unpack,s,t,firstType,secondType]

def firstBank : ((S∩T : Finset I) ⊕ (S\T : Finset I)) ≃ S where
  toFun j := match j with
    | .inl b => ⟨b.val,(mem_inter.mp b.property).1⟩
    | .inr l => ⟨l.val,(mem_sdiff.mp l.property).1⟩
  invFun i := if h : i.val∈T then .inl ⟨i.val,mem_inter.mpr ⟨i.property,h⟩⟩
    else .inr ⟨i.val,mem_sdiff.mpr ⟨i.property,h⟩⟩
  left_inv j := by
    rcases j with b|l
    · simp [(mem_inter.mp b.property).2]
    · simp [(mem_sdiff.mp l.property).2]
  right_inv i := by by_cases h : i.val∈T <;> simp [h]

def secondBank : ((S∩T : Finset I) ⊕ (T\S : Finset I)) ≃ T where
  toFun j := match j with
    | .inl b => ⟨b.val,(mem_inter.mp b.property).2⟩
    | .inr r => ⟨r.val,(mem_sdiff.mp r.property).1⟩
  invFun i := if h : i.val∈S then .inl ⟨i.val,mem_inter.mpr ⟨h,i.property⟩⟩
    else .inr ⟨i.val,mem_sdiff.mpr ⟨i.property,h⟩⟩
  left_inv j := by
    rcases j with b|r
    · simp [(mem_inter.mp b.property).1]
    · simp [(mem_sdiff.mp r.property).2]
  right_inv i := by by_cases h : i.val∈S <;> simp [h]

theorem first_unpacks (j : (S∩T : Finset I) ⊕ (S\T : Finset I)) :
    unpack S T (firstType j)=(firstBank S T j).val := by cases j <;> rfl

theorem second_unpacks (j : (S∩T : Finset I) ⊕ (T\S : Finset I)) :
    unpack S T (secondType j)=(secondBank S T j).val := by cases j <;> rfl

/-- The Hall-and-greedy circuit coloring on the unmodified circuit
index set. Each type occurs once per selected color. The two one-type
counts coincide because each full auxiliary type has the same size. -/
theorem paint_marked_two {V P E C : Type*} [Fintype V] [Fintype C]
    (A : ContractCircuit.System V P E) (real : Finset E) (cs : I→ContractCircuit.Circuit A)
    (cover : ∀ e∈real,∃ i,e∈(cs i).edges)
    (unique : ∀ i j e,e∈(cs i).edges → e∈(cs j).edges → i=j)
    (five : Fintype.card V≤5)
    (marked : ∀ i∈S∪T,∃ e∈(cs i).edges,e∉real) (bound : ℕ)
    (degree : ∀ p,(real.filter (Hits A p)).card≤bound)
    (countS : S.card=Fintype.card C) (countT : T.card=Fintype.card C)
    (hall : 16*bound≤(S\T).card) (room : 10*bound<Fintype.card C) :
    ∃ (paint : I→C) (edgeColor : real→C), Realizes A real cs paint edgeColor ∧
      Function.Bijective (fun i : S=>paint i.val) ∧ Function.Bijective (fun i : T=>paint i.val) := by
  classical
  let perm := partitionEquiv S T
  have covers (e : E) (he : e∈real) : ∃ j : Classification S T,e∈(cs (perm j)).edges := by
    obtain ⟨i,hi⟩ := cover e he
    exact ⟨perm.symm i,by simpa using hi⟩
  have sizeS := Fintype.card_congr (firstBank S T)
  have sizeT := Fintype.card_congr (secondBank S T)
  simp only [Fintype.card_sum,Fintype.card_coe] at sizeS sizeT
  obtain ⟨paint,edgeColor,h,biS,biT⟩ := native_two
    (B:=(S∩T : Finset I)) (L:=(S\T : Finset I)) (R:=(T\S : Finset I)) (N:=((S∪T)ᶜ : Finset I))
    A real (fun j=>cs (perm j)) covers
    (fun i j e he hf=>perm.injective (unique _ _ e he hf)) five
    (fun i=>marked i.val (mem_union_left _ (mem_sdiff.mp i.property).1))
    (fun i=>marked i.val (mem_union_right _ (mem_sdiff.mp i.property).1)) bound degree
    (by simpa only [Fintype.card_coe] using sizeS.trans countS)
    (by simp only [Fintype.card_coe]; omega) (by simpa only [Fintype.card_coe] using hall) room
  refine ⟨paint ∘ perm.symm,edgeColor,⟨?_,h.2⟩,?_,?_⟩
  · intro i e hit
    exact h.1 (perm.symm i) e (by simpa using hit)
  · have eq : (fun i : S=>paint (perm.symm i.val))=(paint ∘ firstType) ∘ (firstBank S T).symm := by
      funext i
      have e := first_unpacks S T ((firstBank S T).symm i)
      have rev : perm (firstType ((firstBank S T).symm i))=i.val := by simpa [perm,partitionEquiv] using e
      exact congrArg paint (perm.symm_apply_eq.mpr rev.symm)
    exact eq ▸ biS.comp (firstBank S T).symm.bijective
  · have eq : (fun i : T=>paint (perm.symm i.val))=(paint ∘ secondType) ∘ (secondBank S T).symm := by
      funext i
      have e := second_unpacks S T ((secondBank S T).symm i)
      have rev : perm (secondType ((secondBank S T).symm i))=i.val := by simpa [perm,partitionEquiv] using e
      exact congrArg paint (perm.symm_apply_eq.mpr rev.symm)
    exact eq ▸ biT.comp (secondBank S T).symm.bijective

end Overfull.ColorCircuits
