import Overfull.V64CompletionInduced

/-! Edge cuts of the graph `H` of Lemma 7.2 with at most one new vertex on
a shore. A set `X` of old vertices has `p(X)` crossing copies in `H`. For an
even set `X` of old vertices and a new vertex `w`, twice the number of
copies between `w` and `X` is at most `p(X)`; with the cut of `X ∪ {w}`
this gives the lower bound `Δ` of the proof. -/

namespace Overfull.V64

open Finset
open scoped Classical

/-- Counting a class along a bijection with a disjoint union. -/
theorem card_filter_equiv_sum {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : α ⊕ β ≃ γ) (P : γ → Prop) {d : DecidablePred P}
    {d₁ : DecidablePred fun a => P (e (.inl a))} {d₂ : DecidablePred fun b => P (e (.inr b))} :
    (univ.filter P).card =
      (univ.filter fun a => P (e (.inl a))).card + (univ.filter fun b => P (e (.inr b))).card := by
  rw [card_filter,card_filter,card_filter,← Equiv.sum_comp e,Fintype.sum_sum_type]
  congr 1 <;> exact sum_congr rfl fun _ _ => by split_ifs <;> rfl

/-- Counting a class of marked objects by the two marks. -/
theorem card_filter_prod_bool {α : Type*} [Fintype α] (P : α × Bool → Prop)
    {d : DecidablePred P} {d₀ : DecidablePred fun a => P (a,false)}
    {d₁ : DecidablePred fun a => P (a,true)} :
    (univ.filter P).card =
      (univ.filter fun a => P (a,false)).card + (univ.filter fun a => P (a,true)).card := by
  rw [card_filter,card_filter,card_filter,Fintype.sum_prod_type,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool]
  split_ifs <;> rfl

/-- Counting two classes that never hold together. -/
theorem card_filter_or {α : Type*} [Fintype α] (p q : α → Prop) (never : ∀ a, ¬ (p a ∧ q a))
    {d : DecidablePred fun a => p a ∨ q a} {dp : DecidablePred p} {dq : DecidablePred q} :
    (univ.filter fun a => p a ∨ q a).card = (univ.filter p).card + (univ.filter q).card := by
  rw [card_filter,card_filter,card_filter,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have h := never a
  split_ifs <;> first | rfl | (exfalso; tauto)

/-- The cut of a set that consists of two disjoint sets. -/
theorem Multigraph.boundary_union_of_mem {V E : Type*} [Fintype E] (G : Multigraph V E)
    {X Y T : Finset V} (dis : Disjoint X Y) (hT : ∀ x, x ∈ T ↔ x ∈ X ∨ x ∈ Y) :
    (G.boundaryEdges T).card + 2 * (G.edgesBetween X Y).card =
      (G.boundaryEdges X).card + (G.boundaryEdges Y).card := by
  have eq : T = X ∪ Y := by
    ext x
    rw [hT,mem_union]
  rw [eq]
  exact G.boundary_union dis

/-- A set and the set of all other vertices have the same cut. -/
theorem Multigraph.boundaryEdges_of_compl {V E : Type*} [Fintype V] [Fintype E]
    (G : Multigraph V E) {X T : Finset V} (hT : ∀ x, x ∈ T ↔ x ∉ X) :
    G.boundaryEdges T = G.boundaryEdges X := by
  have eq : T = Xᶜ := by
    ext x
    rw [hT,mem_compl]
  rw [eq]
  exact G.boundaryEdges_compl X

section Potential

variable {V E : Type} [Fintype E] (L : Multigraph V E) (D : ℕ)

/-- `p(X) = Δ|X| - 2e(X)`. -/
theorem Multigraph.shorePotential_add (bound : ∀ v, L.degree v ≤ D) (A : Finset V) :
    L.shorePotential D A + 2 * L.inducedEdgeCount A = D * A.card := by
  have h := L.sum_degree_shore A
  have bal : (∑ v ∈ A, (D - L.degree v)) + (∑ v ∈ A, L.degree v) = D * A.card := by
    rw [← sum_add_distrib,sum_congr rfl fun v _ => Nat.sub_add_cancel (bound v),sum_const,
      smul_eq_mul,Nat.mul_comm]
  unfold Multigraph.shorePotential
  omega

/-- Feasibility gives `p(X) ≥ Δ` for an odd set `X`. -/
theorem Multigraph.shorePotential_odd (feasible : L.Feasible D) {A : Finset V}
    (odd : Odd A.card) : D ≤ L.shorePotential D A := by
  have identity := L.shorePotential_add D feasible.1 A
  have no := feasible.2 A odd
  have pos := odd.pos
  have expand : D * A.card = D * (A.card - 1) + D := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel pos]
  omega

end Potential

section Parts

variable {V W : Type}

/-- The set of old vertices of `H` given by a set of vertices of `L`. -/
def oldSet (W : Type) (A : Finset V) : Finset (V ⊕ W) := A.map ⟨Sum.inl,Sum.inl_injective⟩

theorem mem_oldSet_inl {A : Finset V} {v : V} : (.inl v : V ⊕ W) ∈ oldSet W A ↔ v ∈ A := by
  unfold oldSet
  rw [mem_map]
  constructor
  · rintro ⟨u,hu,eq⟩
    have same : u = v := Sum.inl.inj eq
    rw [← same]
    exact hu
  · intro h
    exact ⟨v,h,rfl⟩

theorem inr_notMem_oldSet {A : Finset V} (w : W) : (.inr w : V ⊕ W) ∉ oldSet W A := by
  unfold oldSet
  rw [mem_map]
  rintro ⟨u,_,eq⟩
  exact Sum.inl_ne_inr eq

theorem oldPart_oldSet [Fintype V] (A : Finset V) : oldPart (oldSet W A) = A := by
  ext v
  rw [mem_oldPart,mem_oldSet_inl]

theorem newPart_oldSet [Fintype W] (A : Finset V) : newPart (oldSet W A) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro w hw
  exact inr_notMem_oldSet w (mem_newPart.mp hw)

/-- A vertex set of `H` without new vertices. -/
theorem mem_of_newPart_empty [Fintype V] [Fintype W] {S : Finset (V ⊕ W)}
    (new : newPart S = ∅) (x : V ⊕ W) : x ∈ S ↔ x ∈ oldSet W (oldPart S) := by
  rcases x with v | u
  · rw [mem_oldSet_inl,mem_oldPart]
  · constructor
    · intro h
      have mem : u ∈ newPart S := mem_newPart.mpr h
      rw [new] at mem
      exact (notMem_empty _ mem).elim
    · intro h
      exact (inr_notMem_oldSet u h).elim

/-- A vertex set of `H` with exactly one new vertex. -/
theorem mem_of_newPart_singleton [Fintype V] [Fintype W] {S : Finset (V ⊕ W)} {w : W}
    (new : newPart S = {w}) (x : V ⊕ W) :
    x ∈ S ↔ x = .inr w ∨ x ∈ oldSet W (oldPart S) := by
  rcases x with v | u
  · rw [mem_oldSet_inl,mem_oldPart]
    constructor
    · exact Or.inr
    · rintro (h | h)
      · exact (Sum.inl_ne_inr h).elim
      · exact h
  · constructor
    · intro h
      have mem : u ∈ newPart S := mem_newPart.mpr h
      rw [new,mem_singleton] at mem
      exact Or.inl (congrArg Sum.inr mem)
    · rintro (h | h)
      · have mem : u ∈ newPart S := by
          rw [new,mem_singleton]
          exact Sum.inr.inj h
        exact mem_newPart.mp mem
      · exact (inr_notMem_oldSet u h).elim

end Parts

section Missing

variable {V E W : Type} [Fintype E] [Fintype V] (L : Multigraph V E) (D : ℕ)
  (att : Missing L D → W)

/-- The missing incidences at the vertices of a set. -/
theorem card_missing_in (A : Finset V) :
    (univ.filter fun ms : Missing L D => ms.1 ∈ A).card = ∑ v ∈ A, (D - L.degree v) := by
  rw [card_eq_sum_card_fiberwise (f := fun ms : Missing L D => ms.1) (t := A)
    (fun ms h => mem_coe.mpr (mem_filter.mp (mem_coe.mp h)).2)]
  refine sum_congr rfl fun v hv => ?_
  rw [← card_missing_at L D v]
  congr 1
  ext ms
  rw [mem_filter,mem_filter,mem_filter]
  constructor
  · rintro ⟨_,h⟩
    exact ⟨mem_univ _,h⟩
  · rintro ⟨_,h⟩
    have mem : ms.1 ∈ A := by
      rw [h]
      exact hv
    exact ⟨⟨mem_univ _,mem⟩,h⟩

/-- The missing incidences at the vertices of a set that one new vertex
received, by old vertex. -/
theorem card_missing_in_at (A : Finset V) (w : W) :
    (univ.filter fun ms : Missing L D => ms.1 ∈ A ∧ att ms = w).card =
      ∑ v ∈ A, (univ.filter fun ms : Missing L D => ms.1 = v ∧ att ms = w).card := by
  rw [card_eq_sum_card_fiberwise (f := fun ms : Missing L D => ms.1) (t := A)
    (fun ms h => mem_coe.mpr (mem_filter.mp (mem_coe.mp h)).2.1)]
  refine sum_congr rfl fun v hv => ?_
  congr 1
  ext ms
  rw [mem_filter,mem_filter,mem_filter]
  constructor
  · rintro ⟨⟨_,_,h2⟩,h⟩
    exact ⟨mem_univ _,h,h2⟩
  · rintro ⟨_,h,h2⟩
    have mem : ms.1 ∈ A := by
      rw [h]
      exact hv
    exact ⟨⟨mem_univ _,mem,h2⟩,h⟩

end Missing

section Cuts

variable {V E W O : Type} [Fintype E] [Fintype V] [Fintype W] [Fintype O]
  (L : Multigraph V E) (D : ℕ) (att : Missing L D → W) (ord : O → W × W)
  (distinct : ∀ o, (ord o).1 ≠ (ord o).2)

/-- A set of old vertices has `p(X)` crossing copies in `H`: the copies of
`L` that cross it and the copies of its missing incidences. -/
theorem completion_boundary_old (S : Finset (V ⊕ W)) (new : newPart S = ∅) :
    ((completion L D att ord distinct).boundaryEdges S).card =
      L.shorePotential D (oldPart S) := by
  rw [completion_boundary,new]
  have none : (univ.filter fun o : O =>
      ((ord o).1 ∈ (∅ : Finset W) ∨ (ord o).2 ∈ (∅ : Finset W)) ∧
        ¬ ((ord o).1 ∈ (∅ : Finset W) ∧ (ord o).2 ∈ (∅ : Finset W))).card = 0 := by
    rw [card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro o ho
    rcases (mem_filter.mp ho).2.1 with h | h <;> exact notMem_empty _ h
  have all : (univ.filter fun ms : Missing L D =>
      (ms.1 ∈ oldPart S ∨ att ms ∈ (∅ : Finset W)) ∧
        ¬ (ms.1 ∈ oldPart S ∧ att ms ∈ (∅ : Finset W))) =
      univ.filter fun ms : Missing L D => ms.1 ∈ oldPart S := by
    apply filter_congr
    intro ms _
    constructor
    · rintro ⟨h | h,_⟩
      · exact h
      · exact (notMem_empty _ h).elim
    · intro h
      exact ⟨Or.inl h,fun both => notMem_empty _ both.2⟩
  rw [none,all,card_missing_in]
  unfold Multigraph.shorePotential
  omega

/-- The copies between a new vertex and a set of old vertices are the
missing incidences of the set that the new vertex received. -/
theorem completion_edgesBetween (S : Finset (V ⊕ W)) (new : newPart S = ∅) (w : W) :
    ((completion L D att ord distinct).edgesBetween {.inr w} S).card =
      (univ.filter fun ms : Missing L D => ms.1 ∈ oldPart S ∧ att ms = w).card := by
  have noNew (u : W) : (.inr u : V ⊕ W) ∉ S := by
    intro h
    have mem : u ∈ newPart S := mem_newPart.mpr h
    rw [new] at mem
    exact notMem_empty _ mem
  have eq : (completion L D att ord distinct).edgesBetween {.inr w} S =
      (univ.filter fun ms : Missing L D => ms.1 ∈ oldPart S ∧ att ms = w).map
        (missingCopy L D O) := by
    ext x
    rw [Multigraph.mem_edgesBetween,mem_map]
    rcases x with e | o | ms
    · constructor
      · rintro (⟨h,_⟩ | ⟨_,h⟩)
        · exact (Sum.inl_ne_inr (mem_singleton.mp h)).elim
        · exact (Sum.inl_ne_inr (mem_singleton.mp h)).elim
      · rintro ⟨ms,_,eq⟩
        exact (Sum.inr_ne_inl eq).elim
    · constructor
      · rintro (⟨_,h⟩ | ⟨h,_⟩)
        · exact (noNew _ h).elim
        · exact (noNew _ h).elim
      · rintro ⟨ms,_,eq⟩
        exact (Sum.inr_ne_inl (Sum.inr.inj eq)).elim
    · constructor
      · rintro (⟨h,_⟩ | ⟨h1,h2⟩)
        · exact (Sum.inl_ne_inr (mem_singleton.mp h)).elim
        · exact ⟨ms,mem_filter.mpr ⟨mem_univ _,mem_oldPart.mpr h1,
            Sum.inr.inj (mem_singleton.mp h2)⟩,rfl⟩
      · rintro ⟨ms',hms,eq⟩
        have same : ms' = ms := Sum.inr.inj (Sum.inr.inj eq)
        rw [← same]
        obtain ⟨_,h1,h2⟩ := mem_filter.mp hms
        exact Or.inr ⟨mem_oldPart.mp h1,mem_singleton.mpr (congrArg Sum.inr h2)⟩
  rw [eq,card_map]

/-- The cut of a set of old vertices together with one new vertex: the
copies between the two parts are counted in both cuts and are absent from
the cut of the union. -/
theorem completion_cut_new (S T : Finset (V ⊕ W)) (new : newPart S = ∅) (w : W)
    (hT : ∀ x, x ∈ T ↔ x = .inr w ∨ x ∈ S) :
    ((completion L D att ord distinct).boundaryEdges T).card +
        2 * (univ.filter fun ms : Missing L D => ms.1 ∈ oldPart S ∧ att ms = w).card =
      (completion L D att ord distinct).degree (.inr w) + L.shorePotential D (oldPart S) := by
  have dis : Disjoint ({.inr w} : Finset (V ⊕ W)) S := by
    rw [disjoint_singleton_left]
    intro h
    have mem : w ∈ newPart S := mem_newPart.mpr h
    rw [new] at mem
    exact notMem_empty _ mem
  have h := (completion L D att ord distinct).boundary_union_of_mem dis (T := T)
    (fun x => by rw [hT,mem_singleton])
  rw [completion_edgesBetween L D att ord distinct S new w,Multigraph.boundary_singleton,
    completion_boundary_old L D att ord distinct S new] at h
  exact h

end Cuts

section Load

variable {V E W Pair Single : Type} [Fintype E] [Fintype V] [Fintype Pair] [Fintype Single]
  (L : Multigraph V E) (D : ℕ) (att : Missing L D → W)
  (e : (Pair × Bool) ⊕ Single ≃ Missing L D)

private theorem pair_point {R0 R1 Q0 Q1 : Prop} (ne : ¬ (Q0 ∧ Q1))
    {d1 : Decidable (R1 ∧ Q1)} {d0 : Decidable (R0 ∧ Q0)} {r1 : Decidable R1}
    {r0 : Decidable R0} {s : Decidable ((R0 ∧ ¬ R1) ∨ (¬ R0 ∧ R1))} :
    2 * ((if R1 ∧ Q1 then 1 else 0) + (if R0 ∧ Q0 then 1 else 0) : ℕ) ≤
      ((if R1 then 1 else 0) + (if R0 then 1 else 0)) +
        (if (R0 ∧ ¬ R1) ∨ (¬ R0 ∧ R1) then 1 else 0) := by
  split_ifs <;> first | omega | (exfalso; tauto)

/-- For an even set `X` of old vertices and a new vertex `w`, twice the
number of missing incidences of `X` given to `w` is at most `p(X)`. No pair
gives both incidences to `w`. A pair with one incidence in `X` given to `w`
and the other outside `X` is separated by `X`, and separated pairs are at
most as many as the copies of `L` crossing `X`. At most one single
incidence goes to `w`. The parity of `p(X)` removes the remaining one. -/
theorem missing_load_le (bound : ∀ v, L.degree v ≤ D)
    (apart : ∀ p, att (e (.inl (p,false))) ≠ att (e (.inl (p,true))))
    (single : ∀ w, (univ.filter fun x : Single => att (e (.inr x)) = w).card ≤ 1)
    (split : ∀ X : Finset V, (univ.filter fun p : Pair =>
      ((e (.inl (p,false))).1 ∈ X ∧ (e (.inl (p,true))).1 ∉ X) ∨
      ((e (.inl (p,false))).1 ∉ X ∧ (e (.inl (p,true))).1 ∈ X)).card ≤
        (L.boundaryEdges X).card)
    (A : Finset V) (even : Even A.card) (w : W) :
    2 * (univ.filter fun ms : Missing L D => ms.1 ∈ A ∧ att ms = w).card ≤
      L.shorePotential D A := by
  have load : (univ.filter fun ms : Missing L D => ms.1 ∈ A ∧ att ms = w).card =
      (univ.filter fun pb : Pair × Bool =>
        (e (.inl pb)).1 ∈ A ∧ att (e (.inl pb)) = w).card +
      (univ.filter fun x : Single => (e (.inr x)).1 ∈ A ∧ att (e (.inr x)) = w).card :=
    card_filter_equiv_sum e _
  have need : (univ.filter fun ms : Missing L D => ms.1 ∈ A).card =
      (univ.filter fun pb : Pair × Bool => (e (.inl pb)).1 ∈ A).card +
      (univ.filter fun x : Single => (e (.inr x)).1 ∈ A).card :=
    card_filter_equiv_sum e _
  have pairs : 2 * (univ.filter fun pb : Pair × Bool =>
        (e (.inl pb)).1 ∈ A ∧ att (e (.inl pb)) = w).card ≤
      (univ.filter fun pb : Pair × Bool => (e (.inl pb)).1 ∈ A).card +
      (univ.filter fun p : Pair =>
        ((e (.inl (p,false))).1 ∈ A ∧ (e (.inl (p,true))).1 ∉ A) ∨
        ((e (.inl (p,false))).1 ∉ A ∧ (e (.inl (p,true))).1 ∈ A)).card := by
    rw [card_filter,card_filter,card_filter,Fintype.sum_prod_type,Fintype.sum_prod_type,
      mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    rw [Fintype.sum_bool,Fintype.sum_bool]
    exact pair_point (Q0 := att (e (.inl (p,false))) = w) (Q1 := att (e (.inl (p,true))) = w)
      (fun both => apart p (both.1.trans both.2.symm))
  have singles : 2 * (univ.filter fun x : Single =>
        (e (.inr x)).1 ∈ A ∧ att (e (.inr x)) = w).card ≤
      (univ.filter fun x : Single => (e (.inr x)).1 ∈ A).card + 1 := by
    have one : (univ.filter fun x : Single =>
        (e (.inr x)).1 ∈ A ∧ att (e (.inr x)) = w).card ≤ 1 :=
      (card_le_card fun x hx =>
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.2⟩).trans (single w)
    have part : (univ.filter fun x : Single =>
        (e (.inr x)).1 ∈ A ∧ att (e (.inr x)) = w).card ≤
        (univ.filter fun x : Single => (e (.inr x)).1 ∈ A).card :=
      card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.1⟩
    omega
  have total := card_missing_in L D A
  have cut := split A
  have identity := L.shorePotential_add D bound A
  obtain ⟨k,hk⟩ := even
  have product : D * A.card = 2 * (D * k) := by
    rw [hk,Nat.mul_add,Nat.two_mul]
  unfold Multigraph.shorePotential at identity ⊢
  omega

end Load

end Overfull.V64
