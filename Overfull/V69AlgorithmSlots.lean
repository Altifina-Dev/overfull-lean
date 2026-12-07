import Overfull.V69AlgorithmBlockTable

/-! A canonical binary table for contracting the four supplied sets and
retaining each of the listed outside vertices as a singleton. -/

namespace Overfull.V69.Algorithm

open Finset Overfull.V64 Overfull.V64.Multigraph

variable {n : ℕ}

def labels (W : Finset (Fin n)) : (Fin 4 ⊕ W) ≃ Fin (4+W.card) :=
  ((Equiv.refl (Fin 4)).sumCongr (W.orderIsoOfFin rfl).toEquiv.symm).trans finSumFinEquiv

def numberedBlocks (X : Fin 4 → Finset (Fin n)) (W : Finset (Fin n)) (j : Fin (4+W.card)) :=
  Sum.elim X (fun w : W => {w.val}) ((labels W).symm j)

@[simp] theorem numbered_left (X : Fin 4 → Finset (Fin n)) (W : Finset (Fin n)) (i : Fin 4) :
    numberedBlocks X W (labels W (.inl i)) = X i := by simp [numberedBlocks]

@[simp] theorem numbered_right (X : Fin 4 → Finset (Fin n)) (W : Finset (Fin n)) (w : W) :
    numberedBlocks X W (labels W (.inr w)) = {w.val} := by simp [numberedBlocks]

def marked (W : Finset (Fin n)) := univ.map (Function.Embedding.inl.trans (labels W).toEmbedding)

theorem marked_card (W : Finset (Fin n)) : (marked W).card = 4 := by simp [marked]

theorem unmarked_card (W : Finset (Fin n)) : (marked W)ᶜ.card = W.card := by
  rw [card_compl,marked_card,Fintype.card_fin]
  omega

@[simp] theorem mark_left (W : Finset (Fin n)) (i : Fin 4) : labels W (.inl i) ∈ marked W := by
  exact mem_map.mpr ⟨i,mem_univ _,rfl⟩

@[simp] theorem mark_right (W : Finset (Fin n)) (v : W) : labels W (.inr v) ∉ marked W := by
  rintro h
  obtain ⟨i,_,eq⟩ := mem_map.mp h
  exact Sum.inl_ne_inr ((labels W).injective eq)

def outside (X : Fin 4 → Finset (Fin n)) := (univ.biUnion X)ᶜ

theorem numbered_disjoint {X : Fin 4 → Finset (Fin n)} (apart : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    {W : Finset (Fin n)} (old : W ⊆ outside X) :
    ∀ a b, a ≠ b → Disjoint (numberedBlocks X W a) (numberedBlocks X W b) := by
  intro a b
  obtain ⟨i,rfl⟩ := (labels W).surjective a
  obtain ⟨j,rfl⟩ := (labels W).surjective b
  rcases i with i | i <;> rcases j with j | j <;> intro ne <;> simp only [numbered_left,numbered_right]
  · exact apart i j fun eq => ne (by rw [eq])
  · exact disjoint_singleton_right.mpr fun hj => mem_compl.mp (old j.property) (mem_biUnion.mpr ⟨i,mem_univ _,hj⟩)
  · exact disjoint_singleton_left.mpr fun hi => mem_compl.mp (old i.property) (mem_biUnion.mpr ⟨j,mem_univ _,hi⟩)
  · exact disjoint_singleton_left.mpr fun h => ne (congrArg (fun w : W => labels W (.inr w)) (Subtype.ext (mem_singleton.mp h)))

variable {E : Type*} [Fintype E] {G : Multigraph (Fin n) E}

theorem numbered_tight {X : Fin 4 → Finset (Fin n)} {D : ℕ} (family : G.TightFamily D X)
    (W : Finset (Fin n)) (a) : G.Tight D (numberedBlocks X W a) := by
  obtain ⟨i,rfl⟩ := (labels W).surjective a
  rcases i with i | i
  · simpa only [numbered_left] using (family.1 i).2
  · simpa only [numbered_right] using G.tight_singleton D i.val

theorem numbered_projection {X : Fin 4 → Finset (Fin n)} (apart : ∀ i j, i ≠ j → Disjoint (X i) (X j)) :
    ∃ π : Fin n → Fin (4+(outside X).card), ∀ i, vertexFiber π i = numberedBlocks X (outside X) i := by
  let W := outside X
  let B := numberedBlocks X W
  have membership (v : Fin n) : ∃ i, v ∈ B i := by
    by_cases h : v ∈ univ.biUnion X
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      exact ⟨labels W (.inl i),by simpa only [B,numbered_left] using hi⟩
    · exact ⟨labels W (.inr ⟨v,mem_compl.mpr h⟩),by simp [B]⟩
  let π (v : Fin n) := (membership v).choose
  refine ⟨π,?_⟩
  intro i
  ext v
  rw [mem_vertexFiber]
  constructor
  · intro eq
    exact eq ▸ (membership v).choose_spec
  · intro h
    by_contra ne
    exact disjoint_left.mp (numbered_disjoint apart (W := W) Subset.rfl (π v) i ne) (membership v).choose_spec h

open scoped Classical
variable {μ : Sym2 (Fin n) → ℕ} (weights : ∀ p, μ p = (G.bundle p).card)

include weights
theorem numbered_weights {X : Fin 4 → Finset (Fin n)} (family : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    {π : Fin n → Fin (4+(outside X).card)} (fibers : ∀ i, vertexFiber π i = numberedBlocks X (outside X) i) :
    ∀ p, blockTable μ (numberedBlocks X (outside X)) p = ((G.contract π).bundle p).card := by
  let B := numberedBlocks X (outside X)
  intro p
  induction p using Sym2.inductionOn with
  | _ i j =>
    change (if i = j then 0 else weightBetween μ (B i) (B j)) = _
    rw [(G.contract π).bundle_mk]
    change _ = (G.contract π).multiplicity i j
    by_cases ne : i = j
    · simp [ne,Multigraph.multiplicity_self]
    · rw [ite_eq_right ne,weightBetween_edges weights (numbered_disjoint family Subset.rfl i j ne)]
      rw [← fibers i,← fibers j]
      convert! G.edgesBetween_fibers π ne using 1
      congr! 5

end Overfull.V69.Algorithm
