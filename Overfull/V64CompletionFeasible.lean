import Overfull.V64CompletionPairGraph
import Overfull.V64CompletionShore

/-! The graph `H` of Lemma 7.2 is regular and feasible, and has property (2)
of the lemma. An odd edge cut with at most one new vertex on a shore is
covered by the old sets and the sets with one new vertex. Every other edge
cut has at least two new vertices on both shores and is covered by property
(1). Since `H` has even order, the other shore of an odd shore is odd. -/

namespace Overfull.V64

open Finset
open scoped Classical

section Sets

variable {V W : Type} [Fintype V] [Fintype W]

/-- The new vertices are the vertices outside the old ones. -/
theorem card_of_compl_oldVertices {T : Finset (V ⊕ W)}
    (hT : ∀ x, x ∈ T ↔ x ∉ oldVertices V W) : T.card = Fintype.card W := by
  have eq : T = (univ : Finset W).map ⟨Sum.inr,Sum.inr_injective⟩ := by
    ext x
    rw [hT,mem_map]
    rcases x with v | w
    · constructor
      · intro h
        exact (h (inl_mem_oldVertices v)).elim
      · rintro ⟨w,_,eq⟩
        exact (Sum.inr_ne_inl eq).elim
    · constructor
      · intro _
        exact ⟨w,mem_univ _,rfl⟩
      · intro _
        exact inr_notMem_oldVertices w
  rw [eq,card_map,card_univ]

/-- The new vertices of a set. -/
theorem card_new_of_sdiff {S T : Finset (V ⊕ W)}
    (hT : ∀ x, x ∈ T ↔ x ∈ S ∧ x ∉ oldVertices V W) : T.card = (newPart S).card := by
  have eq : T = (newPart S).map ⟨Sum.inr,Sum.inr_injective⟩ := by
    ext x
    rw [hT,mem_map]
    rcases x with v | w
    · constructor
      · intro h
        exact (h.2 (inl_mem_oldVertices v)).elim
      · rintro ⟨w,_,eq⟩
        exact (Sum.inr_ne_inl eq).elim
    · constructor
      · intro h
        exact ⟨w,mem_newPart.mpr h.1,rfl⟩
      · rintro ⟨u,hu,eq⟩
        have same : u = w := Sum.inr.inj eq
        rw [← same]
        exact ⟨mem_newPart.mp hu,inr_notMem_oldVertices u⟩
  rw [eq,card_map]

omit [Fintype V] in
/-- The new vertices of a set and of the set of all other vertices. -/
theorem card_newPart_of_compl {S T : Finset (V ⊕ W)} (hT : ∀ x, x ∈ T ↔ x ∉ S) :
    (newPart T).card + (newPart S).card = Fintype.card W := by
  have eq : newPart T = (newPart S)ᶜ := by
    ext w
    rw [mem_newPart,hT,mem_compl,mem_newPart]
  rw [eq,card_compl]
  have le := card_le_univ (newPart S)
  omega

/-- A set of old vertices has no new vertex. -/
theorem newPart_of_subset_old {S : Finset (V ⊕ W)} (sub : S ⊆ oldVertices V W) :
    newPart S = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro w hw
  exact inr_notMem_oldVertices w (sub (mem_newPart.mp hw))

end Sets

section Regular

variable {V E W O : Type} [Fintype E] [Fintype V] [Fintype O]
  (L : Multigraph V E) (D : ℕ) (att : Missing L D → W) (ord : O → W × W)
  (distinct : ∀ o, (ord o).1 ≠ (ord o).2)

/-- Each old vertex receives precisely its missing incidences, and each new
vertex has degree `Δ` after the split. -/
theorem completion_regular (bound : ∀ v, L.degree v ≤ D)
    (degree : ∀ w, (univ.filter fun o : O => (ord o).1 = w).card +
      (univ.filter fun o : O => (ord o).2 = w).card +
      (univ.filter fun ms : Missing L D => att ms = w).card = D) :
    (completion L D att ord distinct).Regular D := by
  rintro (v | w)
  · exact completion_degree_old L D att ord distinct v (bound v)
  · rw [completion_degree_new]
    exact degree w

end Regular

section Feasible

variable {V E W O Pair Single : Type} [Fintype E] [Fintype V] [Fintype W] [Fintype O]
  [Fintype Pair] [Fintype Single]
  (L : Multigraph V E) (D : ℕ) (att : Missing L D → W) (ord : O → W × W)
  (distinct : ∀ o, (ord o).1 ≠ (ord o).2)
  (e : (Pair × Bool) ⊕ Single ≃ Missing L D)
  (apart : ∀ p, att (e (.inl (p,false))) ≠ att (e (.inl (p,true))))

include apart in
/-- An odd edge cut of `H` with at most one new vertex on one shore has at
least `Δ` copies. -/
theorem completion_odd_cut_few (feasible : L.Feasible D)
    (degree : ∀ w, (univ.filter fun o : O => (ord o).1 = w).card +
      (univ.filter fun o : O => (ord o).2 = w).card +
      (univ.filter fun ms : Missing L D => att ms = w).card = D)
    (single : ∀ w, (univ.filter fun x : Single => att (e (.inr x)) = w).card ≤ 1)
    (split : ∀ X : Finset V, (univ.filter fun p : Pair =>
      ((e (.inl (p,false))).1 ∈ X ∧ (e (.inl (p,true))).1 ∉ X) ∨
      ((e (.inl (p,false))).1 ∉ X ∧ (e (.inl (p,true))).1 ∈ X)).card ≤
        (L.boundaryEdges X).card)
    (S : Finset (V ⊕ W)) (odd : Odd S.card) (few : (newPart S).card ≤ 1) :
    D ≤ ((completion L D att ord distinct).boundaryEdges S).card := by
  have parts := card_parts S
  rcases Nat.eq_zero_or_pos (newPart S).card with zero | pos
  · have new : newPart S = ∅ := card_eq_zero.mp zero
    rw [completion_boundary_old L D att ord distinct S new]
    apply L.shorePotential_odd D feasible
    rw [zero,Nat.add_zero] at parts
    rw [← parts]
    exact odd
  · obtain ⟨w,new⟩ := card_eq_one.mp (by omega : (newPart S).card = 1)
    have cut := completion_cut_new L D att ord distinct (oldSet W (oldPart S)) S
      (newPart_oldSet _) w (mem_of_newPart_singleton new)
    rw [oldPart_oldSet] at cut
    have reg : (completion L D att ord distinct).degree (.inr w) = D := by
      rw [completion_degree_new]
      exact degree w
    have even : Even (oldPart S).card := by
      rw [new,card_singleton] at parts
      obtain ⟨k,hk⟩ := odd
      exact ⟨k,by omega⟩
    have load := missing_load_le L D att e feasible.1 apart single split (oldPart S) even w
    omega

/-- Every odd edge cut of `H` has at least `Δ` copies. -/
theorem completion_odd_cut {r t q : ℕ} (hr : 0 < r) (ht : Fintype.card W = t)
    (qBig : 100 ≤ q) (qt : q - 1 ≤ t ∧ t ≤ q) (pred : q * r < D + 3 * r)
    (capacity : D ≤ r * (q - 1)) (order : Even (Fintype.card V + t))
    (feasible : L.Feasible D)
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
    (S : Finset (V ⊕ W)) (odd : Odd S.card) :
    D ≤ ((completion L D att ord distinct).boundaryEdges S).card := by
  by_cases few : (newPart S).card ≤ 1
  · exact completion_odd_cut_few L D att ord distinct e apart feasible degree single split
      S odd few
  by_cases many : (newPart S).card + 2 ≤ t
  · exact (completion_large_cut L D att ord distinct e apart hr ht qBig qt pred capacity
      degree single split balanced S (by omega) many).le
  · have other : ∀ x, x ∈ Sᶜ ↔ x ∉ S := fun x => mem_compl
    rw [← (completion L D att ord distinct).boundaryEdges_of_compl other]
    apply completion_odd_cut_few L D att ord distinct e apart feasible degree single split
    · rw [card_compl,Fintype.card_sum,ht]
      obtain ⟨a,ha⟩ := order
      obtain ⟨b,hb⟩ := odd
      have le := card_le_univ S
      rw [Fintype.card_sum,ht] at le
      exact ⟨a - b - 1,by omega⟩
    · have sizes := card_newPart_of_compl other
      omega

/-- `H` is feasible. -/
theorem completion_feasible {r t q : ℕ} (hr : 0 < r) (ht : Fintype.card W = t)
    (qBig : 100 ≤ q) (qt : q - 1 ≤ t ∧ t ≤ q) (pred : q * r < D + 3 * r)
    (capacity : D ≤ r * (q - 1)) (order : Even (Fintype.card V + t))
    (feasible : L.Feasible D)
    (degree : ∀ w, (univ.filter fun o : O => (ord o).1 = w).card +
      (univ.filter fun o : O => (ord o).2 = w).card +
      (univ.filter fun ms : Missing L D => att ms = w).card = D)
    (single : ∀ w, (univ.filter fun x : Single => att (e (.inr x)) = w).card ≤ 1)
    (split : ∀ X : Finset V, (univ.filter fun p : Pair =>
      ((e (.inl (p,false))).1 ∈ X ∧ (e (.inl (p,true))).1 ∉ X) ∨
      ((e (.inl (p,false))).1 ∉ X ∧ (e (.inl (p,true))).1 ∈ X)).card ≤
        (L.boundaryEdges X).card)
    (balanced : (pairGraph L D att ord distinct e apart).MultiplicityLE r ∨
      ∀ x y, x ≠ y → r ≤ (pairGraph L D att ord distinct e apart).multiplicity x y) :
    (completion L D att ord distinct).Feasible D := by
  have reg := completion_regular L D att ord distinct feasible.1 degree
  refine ⟨fun x => (reg x).le,fun X odd => ?_⟩
  have cut := completion_odd_cut L D att ord distinct e apart hr ht qBig qt pred capacity
    order feasible degree single split balanced X odd
  have h := (completion L D att ord distinct).sum_degree_shore X
  rw [sum_congr rfl (fun v _ => reg v),sum_const,smul_eq_mul] at h
  have pos := odd.pos
  have expand : X.card * D = D * (X.card - 1) + D := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel pos,Nat.mul_comm]
  omega

end Feasible

section Tight

variable {V E W O : Type} [Fintype E] [Fintype V] [Fintype W] [Fintype O]
  (L : Multigraph V E) (D : ℕ) (att : Missing L D → W) (ord : O → W × W)
  (distinct : ∀ o, (ord o).1 ≠ (ord o).2)

/-- Property (2) of Lemma 7.2. Let `X` be a set of old vertices and `w` a
new vertex with `|∂(X ∪ {w})| = Δ`, so that `p(X) = 2e(w,X)`. The marked
incidences, the incidences at unmarked vertices of deficiency at most
three, and the labels of deficiency at least four bound `e(w,X)` in terms
of `p(X)`; then `p(X) ≤ 64`, all vertices of `X` are marked, and at most
one marked incidence goes to `w`. -/
theorem completion_tight_vertex {r t : ℕ} (ht : 256 ≤ t) (cap : L.MultiplicityLE r)
    (bound : ∀ v, L.degree v ≤ D) (small : r * Fintype.card V < 5 * D) (large : 320 < D)
    (order : Fintype.card V ≤ 5 * t)
    (degree : ∀ w, (univ.filter fun o : O => (ord o).1 = w).card +
      (univ.filter fun o : O => (ord o).2 = w).card +
      (univ.filter fun ms : Missing L D => att ms = w).card = D)
    (labels : ∀ v w, Detachment.Rounds (((D - L.degree v : ℕ) : ℝ) / t)
      (univ.filter fun ms : Missing L D => ms.1 = v ∧ att ms = w).card)
    (marked : ∀ w, Detachment.Rounds
      (((∑ v ∈ L.markedVertices D, (D - L.degree v) : ℕ) : ℝ) / t)
      (univ.filter fun ms : Missing L D => ms.1 ∈ L.markedVertices D ∧ att ms = w).card)
    (low : ∀ w, Detachment.Rounds
      (((∑ v ∈ univ.filter (fun v => v ∉ L.markedVertices D ∧ D - L.degree v ≤ 3),
        (D - L.degree v) : ℕ) : ℝ) / t)
      (univ.filter fun ms : Missing L D =>
        ms.1 ∈ univ.filter (fun v => v ∉ L.markedVertices D ∧ D - L.degree v ≤ 3) ∧
          att ms = w).card)
    (S T : Finset (V ⊕ W)) (new : newPart S = ∅) (w : W)
    (hT : ∀ x, x ∈ T ↔ x = .inr w ∨ x ∈ S)
    (tight : ((completion L D att ord distinct).boundaryEdges T).card = D) :
    ((completion L D att ord distinct).edgesBetween {.inr w} S).card ≤ 1 := by
  have cut := completion_cut_new L D att ord distinct S T new w hT
  have reg : (completion L D att ord distinct).degree (.inr w) = D := by
    rw [completion_degree_new]
    exact degree w
  have m := marked w
  have l := low w
  rw [card_missing_in_at] at m l cut
  rw [completion_edgesBetween L D att ord distinct S new w,card_missing_in_at]
  exact L.tight_detached_vertex ht cap bound small large order
    (fun v => (univ.filter fun ms : Missing L D => ms.1 = v ∧ att ms = w).card)
    (fun v => labels v w) m l (oldPart S) (by omega)

end Tight

end Overfull.V64
