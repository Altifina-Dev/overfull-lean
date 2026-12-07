import Overfull.V64CompletionGraph

/-! Edge cuts of the graph `H` of Lemma 7.2. A vertex set of `H` has an old
part and a new part, and its crossing copies are counted by kind: copies of
`L` crossing the old part, ordinary copies crossing the new part, and
copies of missing incidences with exactly one end in the set. -/

namespace Overfull.V64

open Finset
open scoped Classical

/-- Counting a class in a disjoint union by its two sides. -/
theorem card_filter_sum {α β : Type*} [Fintype α] [Fintype β] (p : α ⊕ β → Prop)
    {d : DecidablePred p} {d₁ : DecidablePred fun a => p (.inl a)}
    {d₂ : DecidablePred fun b => p (.inr b)} :
    (univ.filter p).card =
      (univ.filter fun a => p (.inl a)).card + (univ.filter fun b => p (.inr b)).card := by
  rw [card_filter,card_filter,card_filter,Fintype.sum_sum_type]
  congr 1 <;> exact sum_congr rfl fun _ _ => by split_ifs <;> rfl

section Parts

variable {V W : Type} [Fintype V] [Fintype W]

/-- The old vertices of a vertex set of `H`. -/
noncomputable def oldPart (S : Finset (V ⊕ W)) : Finset V := univ.filter fun v => .inl v ∈ S

/-- The new vertices of a vertex set of `H`. -/
noncomputable def newPart (S : Finset (V ⊕ W)) : Finset W := univ.filter fun w => .inr w ∈ S

omit [Fintype W] in
theorem mem_oldPart {S : Finset (V ⊕ W)} {v : V} : v ∈ oldPart S ↔ .inl v ∈ S := by
  unfold oldPart
  rw [mem_filter]
  exact ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩

omit [Fintype V] in
theorem mem_newPart {S : Finset (V ⊕ W)} {w : W} : w ∈ newPart S ↔ .inr w ∈ S := by
  unfold newPart
  rw [mem_filter]
  exact ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩

theorem card_parts (S : Finset (V ⊕ W)) : S.card = (oldPart S).card + (newPart S).card := by
  unfold oldPart newPart
  rw [← card_filter_sum (fun x : V ⊕ W => x ∈ S) (d := inferInstance)]
  congr 1
  ext x
  rw [mem_filter]
  exact ⟨fun h => ⟨mem_univ _,h⟩,fun h => h.2⟩

end Parts

variable {V E W O : Type} [Fintype E] [Fintype V] [Fintype W] [Fintype O]
  (L : Multigraph V E) (D : ℕ) (att : Missing L D → W) (ord : O → W × W)
  (distinct : ∀ o, (ord o).1 ≠ (ord o).2)

omit [Fintype W] in
theorem completion_crosses_old (S : Finset (V ⊕ W)) (e : E) :
    (completion L D att ord distinct).Crosses S (.inl e) ↔ L.Crosses (oldPart S) e := by
  rw [Multigraph.crosses_iff_ends,Multigraph.crosses_iff_ends,mem_oldPart,mem_oldPart]
  exact Iff.rfl

theorem completion_crosses_ord (S : Finset (V ⊕ W)) (o : O) :
    (completion L D att ord distinct).Crosses S (.inr (.inl o)) ↔
      ((ord o).1 ∈ newPart S ∨ (ord o).2 ∈ newPart S) ∧
        ¬ ((ord o).1 ∈ newPart S ∧ (ord o).2 ∈ newPart S) := by
  rw [Multigraph.crosses_iff_ends,mem_newPart,mem_newPart]
  exact Iff.rfl

theorem completion_crosses_missing (S : Finset (V ⊕ W)) (ms : Missing L D) :
    (completion L D att ord distinct).Crosses S (.inr (.inr ms)) ↔
      (ms.1 ∈ oldPart S ∨ att ms ∈ newPart S) ∧
        ¬ (ms.1 ∈ oldPart S ∧ att ms ∈ newPart S) := by
  rw [Multigraph.crosses_iff_ends,mem_oldPart,mem_newPart]
  exact Iff.rfl

/-- The crossing copies of a vertex set of `H`, by kind. -/
theorem completion_boundary (S : Finset (V ⊕ W)) :
    ((completion L D att ord distinct).boundaryEdges S).card =
      (L.boundaryEdges (oldPart S)).card +
      ((univ.filter fun o : O => ((ord o).1 ∈ newPart S ∨ (ord o).2 ∈ newPart S) ∧
          ¬ ((ord o).1 ∈ newPart S ∧ (ord o).2 ∈ newPart S)).card +
        (univ.filter fun ms : Missing L D => (ms.1 ∈ oldPart S ∨ att ms ∈ newPart S) ∧
          ¬ (ms.1 ∈ oldPart S ∧ att ms ∈ newPart S)).card) := by
  unfold Multigraph.boundaryEdges
  rw [card_filter_sum _ (d₁ := fun _ => Classical.propDecidable _)
      (d₂ := fun _ => Classical.propDecidable _),
    card_filter_sum _ (d₁ := fun _ => Classical.propDecidable _)
      (d₂ := fun _ => Classical.propDecidable _)]
  congr 1
  · exact congrArg card (filter_congr fun e _ => completion_crosses_old L D att ord distinct S e)
  · congr 1
    · exact congrArg card
        (filter_congr fun o _ => completion_crosses_ord L D att ord distinct S o)
    · exact congrArg card
        (filter_congr fun ms _ => completion_crosses_missing L D att ord distinct S ms)

end Overfull.V64
