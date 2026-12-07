import Overfull.V64SharpAttachments

/-! Retain at most tr labels of each of two disjoint bundles and assign
them to t tips with capacity r at each tip. Other labels go to the first tip. -/

namespace Overfull.V64.SharpExpansion

open Finset
open scoped Classical

variable {E : Type*}

private theorem pack (B : Finset E) {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    ∃ (C : Finset E) (tag : E → Fin t × Fin r), C ⊆ B ∧ C.card = min (t*r) B.card ∧
      Set.InjOn tag C := by
  classical
  obtain ⟨C,sub,size⟩ := exists_subset_card_eq (min_le_right (t*r) B.card)
  have room : Fintype.card C ≤ Fintype.card (Fin t × Fin r) := by
    rw [Fintype.card_coe,size,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact min_le_left _ _
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le room
  let tag (e : E) := if h : e ∈ C then f ⟨e,h⟩ else (⟨0,ht⟩,⟨0,hr⟩)
  refine ⟨C,tag,sub,size,?_⟩
  intro a ha b hb eq
  change a ∈ C at ha
  change b ∈ C at hb
  simp only [tag,dite_eq_left ha,dite_eq_left hb] at eq
  exact congrArg Subtype.val (f.injective eq)

private theorem tip_bound {t r : ℕ} {A B C : Finset E} {assign : A → Fin t} {tag : E → Fin t × Fin r}
    (inside : ∀ a : A, a.val ∈ B → a.val ∈ C) (tags : ∀ a : A, a.val ∈ C → assign a = (tag a.val).1)
    (inject : Set.InjOn tag C) (i : Fin t) :
    ((univ : Finset A).filter (fun a => assign a = i ∧ a.val ∈ B)).card ≤ r := by
  have bound := card_le_card_of_injOn (t := (univ : Finset (Fin r))) (fun a : A => (tag a.val).2)
    (s := univ.filter (fun a : A => assign a = i ∧ a.val ∈ B)) (fun _ _ => mem_univ _) (by
      intro a ha b hb same
      obtain ⟨atA,inA⟩ := (mem_filter.mp ha).2
      obtain ⟨atB,inB⟩ := (mem_filter.mp hb).2
      have ca := inside a inA
      have cb := inside b inB
      exact Subtype.ext (inject ca cb (Prod.ext (((tags a ca).symm.trans atA).trans
        (atB.symm.trans (tags b cb))) same)))
  simpa only [card_univ,Fintype.card_fin] using bound

variable [Fintype E]

structure Distribution (B C : Finset E) (t r : ℕ) where
  keep : Finset E
  assign : keep → Fin t
  other : univ \ (B ∪ C) ⊆ keep
  firstTip : ∀ a : keep, a.val ∉ B → a.val ∉ C → (assign a).val = 0
  boundB : ∀ i, ((univ : Finset keep).filter (fun a => assign a = i ∧ a.val ∈ B)).card ≤ r
  boundC : ∀ i, ((univ : Finset keep).filter (fun a => assign a = i ∧ a.val ∈ C)).card ≤ r
  retained : ∀ F : Finset E, B ⊆ F → C ⊆ F → (keep ∩ F).card =
    F.card - (B.card+C.card) + min (t*r) B.card + min (t*r) C.card

theorem distribute {B C : Finset E} (dis : Disjoint B C) {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    Nonempty (Distribution B C t r) := by
  classical
  obtain ⟨B',tagB,subB,sizeB,injB⟩ := pack B ht hr
  obtain ⟨C',tagC,subC,sizeC,injC⟩ := pack C ht hr
  let K := ((univ \ (B ∪ C)) ∪ B') ∪ C'
  let assign (e : K) := if e.val ∈ B' then (tagB e.val).1 else if e.val ∈ C' then (tagC e.val).1 else ⟨0,ht⟩
  have linkB (a : K) (h : a.val ∈ B) : a.val ∈ B' := by
    have mem := a.property
    simp only [K,mem_union,mem_sdiff,mem_univ,true_and] at mem
    exact mem.elim (fun h' => h'.elim (fun no => (no (Or.inl h)).elim) id)
      (fun hh => (disjoint_left.mp dis h (subC hh)).elim)
  have linkC (a : K) (h : a.val ∈ C) : a.val ∈ C' := by
    have mem := a.property
    simp only [K,mem_union,mem_sdiff,mem_univ,true_and] at mem
    exact mem.elim (fun h' => h'.elim (fun no => (no (Or.inr h)).elim)
      (fun hh => (disjoint_left.mp dis (subB hh) h).elim)) id
  have tagsB (a : K) (h : a.val ∈ B') : assign a = (tagB a.val).1 := by simp [assign,h]
  have tagsC (a : K) (h : a.val ∈ C') : assign a = (tagC a.val).1 := by
    have outside : a.val ∉ B' := fun hh => disjoint_left.mp dis (subB hh) (subC h)
    simp [assign,h,outside]
  refine ⟨⟨K,assign,?_,?_,tip_bound linkB tagsB injB,tip_bound linkC tagsC injC,?_⟩⟩
  · intro e he
    exact mem_union_left _ (mem_union_left _ he)
  · intro a hB hC
    have aB : a.val ∉ B' := fun h => hB (subB h)
    have aC : a.val ∉ C' := fun h => hC (subC h)
    simp [assign,aB,aC]
  · intro F bF cF
    have eq : K ∩ F = ((F \ (B ∪ C)) ∪ B') ∪ C' := by
      ext e
      simp only [K,mem_inter,mem_union,mem_sdiff,mem_univ,true_and]
      have hb : e ∈ B' → e ∈ F := fun h => bF (subB h)
      have hc : e ∈ C' → e ∈ F := fun h => cF (subC h)
      tauto
    have apartB : Disjoint (F \ (B ∪ C)) B' := disjoint_left.mpr
      (fun e he hb => (mem_sdiff.mp he).2 (mem_union_left _ (subB hb)))
    have apartC : Disjoint ((F \ (B ∪ C)) ∪ B') C' := disjoint_left.mpr (by
      intro e he hc
      rcases mem_union.mp he with outside | hb
      · exact (mem_sdiff.mp outside).2 (mem_union_right _ (subC hc))
      · exact disjoint_left.mp dis (subB hb) (subC hc))
    rw [eq,card_union_of_disjoint apartC,card_union_of_disjoint apartB,
      card_sdiff_of_subset (union_subset bF cF),card_union_of_disjoint dis,sizeB,sizeC]

end Overfull.V64.SharpExpansion
