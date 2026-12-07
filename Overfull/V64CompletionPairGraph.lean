import Overfull.V64CompletionOldCuts
import Overfull.V64CompletionCuts

/-! The graph `Q'[W]` on the new vertices in the proof of Lemma 7.2, before
its edges carrying old labels are replaced, and property (1) of the lemma.
Every edge of `Q'[W]` is represented in `H` by a copy or by a path: an
ordinary edge by its copy, the edge of a pair by its two new copies and the
old path of the pair. An edge of `Q'[W]` across a set of new vertices gives
a crossing copy of `H`, and distinct edges give distinct copies. -/

namespace Overfull.V64

open Finset
open scoped Classical

section PairGraph

variable {V E W O Pair Single : Type} [Fintype E]
  (L : Multigraph V E) (D : ℕ) (att : Missing L D → W) (ord : O → W × W)
  (distinct : ∀ o, (ord o).1 ≠ (ord o).2)
  (e : (Pair × Bool) ⊕ Single ≃ Missing L D)
  (apart : ∀ p, att (e (.inl (p,false))) ≠ att (e (.inl (p,true))))

/-- The graph `Q'[W]`: the ordinary edges, and for each pair of missing
incidences an edge between the two new vertices that received them. -/
def pairGraph : Multigraph W (O ⊕ Pair) where
  ends x := match x with
    | .inl o => ord o
    | .inr p => (att (e (.inl (p,false))),att (e (.inl (p,true))))
  loopless := by
    rintro (o | p)
    · exact distinct o
    · exact apart p

variable [Fintype V] [Fintype O] [Fintype Pair] [Fintype Single]

/-- The degree of a new vertex in `Q'[W]`, together with its edges to `z`,
is its degree in `Q'`. -/
theorem pairGraph_degree (w : W) :
    (pairGraph L D att ord distinct e apart).degree w +
        (univ.filter fun x : Single => att (e (.inr x)) = w).card =
      (univ.filter fun o : O => (ord o).1 = w).card +
        (univ.filter fun o : O => (ord o).2 = w).card +
        (univ.filter fun ms : Missing L D => att ms = w).card := by
  have incidence : (pairGraph L D att ord distinct e apart).degree w =
      (univ.filter fun o : O => (ord o).1 = w ∨ (ord o).2 = w).card +
      (univ.filter fun p : Pair =>
        att (e (.inl (p,false))) = w ∨ att (e (.inl (p,true))) = w).card := by
    unfold Multigraph.degree Multigraph.incidentEdges
    rw [card_filter_sum _ (d₁ := fun _ => Classical.propDecidable _)
      (d₂ := fun _ => Classical.propDecidable _)]
    congr 1
    · exact congrArg card (filter_congr fun o _ =>
        ⟨fun h => Or.imp Eq.symm Eq.symm h,fun h => Or.imp Eq.symm Eq.symm h⟩)
    · exact congrArg card (filter_congr fun p _ =>
        ⟨fun h => Or.imp Eq.symm Eq.symm h,fun h => Or.imp Eq.symm Eq.symm h⟩)
  have ordinary : (univ.filter fun o : O => (ord o).1 = w ∨ (ord o).2 = w).card =
      (univ.filter fun o : O => (ord o).1 = w).card +
        (univ.filter fun o : O => (ord o).2 = w).card :=
    card_filter_or (fun o : O => (ord o).1 = w) (fun o : O => (ord o).2 = w)
      fun o both => distinct o (both.1.trans both.2.symm)
  have paired : (univ.filter fun p : Pair =>
        att (e (.inl (p,false))) = w ∨ att (e (.inl (p,true))) = w).card =
      (univ.filter fun p : Pair => att (e (.inl (p,false))) = w).card +
        (univ.filter fun p : Pair => att (e (.inl (p,true))) = w).card :=
    card_filter_or (fun p : Pair => att (e (.inl (p,false))) = w)
      (fun p : Pair => att (e (.inl (p,true))) = w)
      fun p both => apart p (both.1.trans both.2.symm)
  have received : (univ.filter fun ms : Missing L D => att ms = w).card =
      (univ.filter fun pb : Pair × Bool => att (e (.inl pb)) = w).card +
        (univ.filter fun x : Single => att (e (.inr x)) = w).card :=
    card_filter_equiv_sum e _
  have marks : (univ.filter fun pb : Pair × Bool => att (e (.inl pb)) = w).card =
      (univ.filter fun p : Pair => att (e (.inl (p,false))) = w).card +
        (univ.filter fun p : Pair => att (e (.inl (p,true))) = w).card :=
    card_filter_prod_bool _
  omega

private theorem cross_point {R0 R1 B0 B1 : Prop}
    {c : Decidable ((B0 ∨ B1) ∧ ¬ (B0 ∧ B1))} {m1 : Decidable ((R1 ∨ B1) ∧ ¬ (R1 ∧ B1))}
    {m0 : Decidable ((R0 ∨ B0) ∧ ¬ (R0 ∧ B0))} {s : Decidable ((R0 ∧ ¬ R1) ∨ (¬ R0 ∧ R1))} :
    (if (B0 ∨ B1) ∧ ¬ (B0 ∧ B1) then 1 else 0 : ℕ) ≤
      ((if (R1 ∨ B1) ∧ ¬ (R1 ∧ B1) then 1 else 0) +
        (if (R0 ∨ B0) ∧ ¬ (R0 ∧ B0) then 1 else 0)) +
        (if (R0 ∧ ¬ R1) ∨ (¬ R0 ∧ R1) then 1 else 0) := by
  split_ifs <;> first | omega | (exfalso; tauto)

variable [Fintype W]

/-- The edges of `Q'[W]` across the new part of a vertex set of `H` are at
most as many as the copies of `H` across the set. The edge of a pair across
the new part has a crossing new copy, or its two old vertices are separated
by the old part; pairs separated by the old part are at most as many as the
copies of `L` across it. -/
theorem pairGraph_boundary_le
    (split : ∀ X : Finset V, (univ.filter fun p : Pair =>
      ((e (.inl (p,false))).1 ∈ X ∧ (e (.inl (p,true))).1 ∉ X) ∨
      ((e (.inl (p,false))).1 ∉ X ∧ (e (.inl (p,true))).1 ∈ X)).card ≤
        (L.boundaryEdges X).card)
    (S : Finset (V ⊕ W)) :
    ((pairGraph L D att ord distinct e apart).boundaryEdges (newPart S)).card ≤
      ((completion L D att ord distinct).boundaryEdges S).card := by
  rw [completion_boundary]
  have cut : ((pairGraph L D att ord distinct e apart).boundaryEdges (newPart S)).card =
      (univ.filter fun o : O => ((ord o).1 ∈ newPart S ∨ (ord o).2 ∈ newPart S) ∧
          ¬ ((ord o).1 ∈ newPart S ∧ (ord o).2 ∈ newPart S)).card +
      (univ.filter fun p : Pair =>
        (att (e (.inl (p,false))) ∈ newPart S ∨ att (e (.inl (p,true))) ∈ newPart S) ∧
          ¬ (att (e (.inl (p,false))) ∈ newPart S ∧
            att (e (.inl (p,true))) ∈ newPart S)).card := by
    unfold Multigraph.boundaryEdges
    rw [card_filter_sum _ (d₁ := fun _ => Classical.propDecidable _)
      (d₂ := fun _ => Classical.propDecidable _)]
    congr 1
    · exact congrArg card (filter_congr fun o _ => Multigraph.crosses_iff_ends _ _ _)
    · exact congrArg card (filter_congr fun p _ => Multigraph.crosses_iff_ends _ _ _)
  have missing : (univ.filter fun ms : Missing L D =>
        (ms.1 ∈ oldPart S ∨ att ms ∈ newPart S) ∧
          ¬ (ms.1 ∈ oldPart S ∧ att ms ∈ newPart S)).card =
      (univ.filter fun pb : Pair × Bool =>
        ((e (.inl pb)).1 ∈ oldPart S ∨ att (e (.inl pb)) ∈ newPart S) ∧
          ¬ ((e (.inl pb)).1 ∈ oldPart S ∧ att (e (.inl pb)) ∈ newPart S)).card +
      (univ.filter fun x : Single =>
        ((e (.inr x)).1 ∈ oldPart S ∨ att (e (.inr x)) ∈ newPart S) ∧
          ¬ ((e (.inr x)).1 ∈ oldPart S ∧ att (e (.inr x)) ∈ newPart S)).card :=
    card_filter_equiv_sum e _
  have pairs : (univ.filter fun p : Pair =>
        (att (e (.inl (p,false))) ∈ newPart S ∨ att (e (.inl (p,true))) ∈ newPart S) ∧
          ¬ (att (e (.inl (p,false))) ∈ newPart S ∧
            att (e (.inl (p,true))) ∈ newPart S)).card ≤
      (univ.filter fun pb : Pair × Bool =>
        ((e (.inl pb)).1 ∈ oldPart S ∨ att (e (.inl pb)) ∈ newPart S) ∧
          ¬ ((e (.inl pb)).1 ∈ oldPart S ∧ att (e (.inl pb)) ∈ newPart S)).card +
      (univ.filter fun p : Pair =>
        ((e (.inl (p,false))).1 ∈ oldPart S ∧ (e (.inl (p,true))).1 ∉ oldPart S) ∨
        ((e (.inl (p,false))).1 ∉ oldPart S ∧ (e (.inl (p,true))).1 ∈ oldPart S)).card := by
    rw [card_filter,card_filter,card_filter,Fintype.sum_prod_type,← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    rw [Fintype.sum_bool]
    exact cross_point
  have cutL := split (oldPart S)
  omega

/-- Property (1) of Lemma 7.2: an edge cut of `H` with at least two new
vertices on each side has more than `Δ` copies. -/
theorem completion_large_cut {r t q : ℕ} (hr : 0 < r) (ht : Fintype.card W = t)
    (qBig : 100 ≤ q) (qt : q - 1 ≤ t ∧ t ≤ q) (pred : q * r < D + 3 * r)
    (capacity : D ≤ r * (q - 1))
    (degree : ∀ w, (univ.filter fun o : O => (ord o).1 = w).card +
      (univ.filter fun o : O => (ord o).2 = w).card +
      (univ.filter fun ms : Missing L D => att ms = w).card = D)
    (single : ∀ w, (univ.filter fun x : Single => att (e (.inr x)) = w).card ≤ 1)
    (split : ∀ X : Finset V, (univ.filter fun p : Pair =>
      ((e (.inl (p,false))).1 ∈ X ∧ (e (.inl (p,true))).1 ∉ X) ∨
      ((e (.inl (p,false))).1 ∉ X ∧ (e (.inl (p,true))).1 ∈ X)).card ≤
        (L.boundaryEdges X).card)
    (balanced : (pairGraph L D att ord distinct e apart).MultiplicityLE r ∨
      ∀ x y, x ≠ y → r ≤ (pairGraph L D att ord distinct e apart).multiplicity x y)
    (S : Finset (V ⊕ W)) (two : 2 ≤ (newPart S).card) (rest : (newPart S).card + 2 ≤ t) :
    D < ((completion L D att ord distinct).boundaryEdges S).card := by
  have deg (w : W) : D ≤ (pairGraph L D att ord distinct e apart).degree w + 1 := by
    have h := pairGraph_degree L D att ord distinct e apart w
    have d := degree w
    have s := single w
    omega
  have transfer := pairGraph_boundary_le L D att ord distinct e apart split S
  by_cases smaller : 2 * (newPart S).card ≤ t
  · exact lt_of_lt_of_le ((pairGraph L D att ord distinct e apart).detached_large_cut hr ht
      qBig qt pred capacity deg balanced (newPart S) two smaller) transfer
  · have size : (newPart S)ᶜ.card = t - (newPart S).card := by
      rw [card_compl,ht]
    have h := (pairGraph L D att ord distinct e apart).detached_large_cut hr ht
      qBig qt pred capacity deg balanced (newPart S)ᶜ (by omega) (by omega)
    rw [Multigraph.boundaryEdges_compl] at h
    exact lt_of_lt_of_le h transfer

end PairGraph

end Overfull.V64
