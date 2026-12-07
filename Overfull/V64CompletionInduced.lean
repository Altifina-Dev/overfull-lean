import Overfull.V64CompletionBoundary

/-! Multiplicities of the graph `H` of Lemma 7.2, and the fact that `L` is
its induced subgraph on the old vertices. -/

namespace Overfull.V64

open Finset
open scoped Classical

theorem Multigraph.ext_ends {V E : Type*} {G H : Multigraph V E}
    (h : ∀ e, G.ends e = H.ends e) : G = H := by
  cases G
  cases H
  simp only [Multigraph.mk.injEq]
  funext e
  exact h e

variable {V E W O : Type} [Fintype E] [Fintype V] [Fintype O]
  (L : Multigraph V E) (D : ℕ) (att : Missing L D → W) (ord : O → W × W)
  (distinct : ∀ o, (ord o).1 ≠ (ord o).2)

/-- The multiplicities of `H`: those of `L` between old vertices, the
missing incidences of `v` given to `w` between an old vertex `v` and a new
vertex `w`, and the ordinary copies between two new vertices. -/
theorem completion_cap {r : ℕ} (cap : L.MultiplicityLE r)
    (oldNew : ∀ v w, (univ.filter fun ms : Missing L D => ms.1 = v ∧ att ms = w).card ≤ r)
    (newNew : ∀ w w', (univ.filter fun o : O => ord o = (w,w') ∨ ord o = (w',w)).card ≤ r) :
    (completion L D att ord distinct).MultiplicityLE r := by
  intro x y
  change ((completion L D att ord distinct).parallelEdges x y).card ≤ r
  unfold Multigraph.parallelEdges
  rw [card_filter_sum _ (d₁ := fun _ => Classical.propDecidable _)
      (d₂ := fun _ => Classical.propDecidable _),
    card_filter_sum _ (d₁ := fun _ => Classical.propDecidable _)
      (d₂ := fun _ => Classical.propDecidable _)]
  rcases x with u | w <;> rcases y with v | w'
  · have old : (univ.filter fun e : E =>
        (completion L D att ord distinct).Joins (.inl u) (.inl v) (.inl e)).card ≤ r := by
      refine (card_le_card fun e he => ?_).trans (cap u v)
      have j := (mem_filter.mp he).2
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      simp only [Multigraph.Joins,completion,Prod.mk.injEq,Sum.inl.injEq] at j
      rcases j with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Prod.ext h1 h2)
    have none1 : (univ.filter fun o : O =>
        (completion L D att ord distinct).Joins (.inl u) (.inl v) (.inr (.inl o))).card = 0 := by
      rw [card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro o ho
      have j := (mem_filter.mp ho).2
      simp [Multigraph.Joins,completion] at j
    have none2 : (univ.filter fun ms : Missing L D =>
        (completion L D att ord distinct).Joins (.inl u) (.inl v) (.inr (.inr ms))).card = 0 := by
      rw [card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro ms hms
      have j := (mem_filter.mp hms).2
      simp [Multigraph.Joins,completion] at j
    omega
  · have none0 : (univ.filter fun e : E =>
        (completion L D att ord distinct).Joins (.inl u) (.inr w') (.inl e)).card = 0 := by
      rw [card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have j := (mem_filter.mp he).2
      simp [Multigraph.Joins,completion] at j
    have none1 : (univ.filter fun o : O =>
        (completion L D att ord distinct).Joins (.inl u) (.inr w') (.inr (.inl o))).card = 0 := by
      rw [card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro o ho
      have j := (mem_filter.mp ho).2
      simp [Multigraph.Joins,completion] at j
    have some2 : (univ.filter fun ms : Missing L D =>
        (completion L D att ord distinct).Joins (.inl u) (.inr w') (.inr (.inr ms))).card ≤ r := by
      refine (card_le_card fun ms hms => ?_).trans (oldNew u w')
      have j := (mem_filter.mp hms).2
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      simp only [Multigraph.Joins,completion,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,
        reduceCtorEq,and_false,or_false] at j
      exact j
    omega
  · have none0 : (univ.filter fun e : E =>
        (completion L D att ord distinct).Joins (.inr w) (.inl v) (.inl e)).card = 0 := by
      rw [card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have j := (mem_filter.mp he).2
      simp [Multigraph.Joins,completion] at j
    have none1 : (univ.filter fun o : O =>
        (completion L D att ord distinct).Joins (.inr w) (.inl v) (.inr (.inl o))).card = 0 := by
      rw [card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro o ho
      have j := (mem_filter.mp ho).2
      simp [Multigraph.Joins,completion] at j
    have some2 : (univ.filter fun ms : Missing L D =>
        (completion L D att ord distinct).Joins (.inr w) (.inl v) (.inr (.inr ms))).card ≤ r := by
      refine (card_le_card fun ms hms => ?_).trans (oldNew v w)
      have j := (mem_filter.mp hms).2
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      simp only [Multigraph.Joins,completion,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,
        reduceCtorEq,and_false,false_or] at j
      exact j
    omega
  · have none0 : (univ.filter fun e : E =>
        (completion L D att ord distinct).Joins (.inr w) (.inr w') (.inl e)).card = 0 := by
      rw [card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have j := (mem_filter.mp he).2
      simp [Multigraph.Joins,completion] at j
    have some1 : (univ.filter fun o : O =>
        (completion L D att ord distinct).Joins (.inr w) (.inr w') (.inr (.inl o))).card ≤ r := by
      refine (card_le_card fun o ho => ?_).trans (newNew w w')
      have j := (mem_filter.mp ho).2
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      simp only [Multigraph.Joins,completion,Prod.mk.injEq,Sum.inr.injEq] at j
      rcases j with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Prod.ext h1 h2)
    have none2 : (univ.filter fun ms : Missing L D =>
        (completion L D att ord distinct).Joins (.inr w) (.inr w') (.inr (.inr ms))).card = 0 := by
      rw [card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro ms hms
      have j := (mem_filter.mp hms).2
      simp [Multigraph.Joins,completion] at j
    omega

/-- The old vertices of `H`. -/
noncomputable def oldVertices (V W : Type) [Fintype V] : Finset (V ⊕ W) :=
  univ.map ⟨Sum.inl,Sum.inl_injective⟩

omit [Fintype E] [Fintype O] in
theorem inl_mem_oldVertices (v : V) : (.inl v : V ⊕ W) ∈ oldVertices V W :=
  mem_map.mpr ⟨v,mem_univ _,rfl⟩

omit [Fintype E] [Fintype O] in
theorem inr_notMem_oldVertices (w : W) : (.inr w : V ⊕ W) ∉ oldVertices V W := by
  intro h
  obtain ⟨v,_,eq⟩ := mem_map.mp h
  exact Sum.inl_ne_inr eq

omit [Fintype E] [Fintype O] in
theorem card_compl_oldVertices [Fintype W] : (oldVertices V W)ᶜ.card = Fintype.card W := by
  rw [card_compl,Fintype.card_sum]
  unfold oldVertices
  rw [card_map,card_univ]
  omega

/-- `L` is the subgraph of `H` induced on the old vertices. -/
theorem completion_induced :
    L.InducedAt (completion L D att ord distinct) (oldVertices V W) := by
  have vertexBij : Function.Bijective
      (fun v : V => (⟨.inl v,inl_mem_oldVertices v⟩ : oldVertices V W)) := by
    constructor
    · intro a b h
      exact Sum.inl.inj (congrArg Subtype.val h)
    · rintro ⟨x,hx⟩
      obtain ⟨v,_,rfl⟩ := mem_map.mp hx
      exact ⟨v,rfl⟩
  have edgeMem (e : E) : (.inl e : E ⊕ O ⊕ Missing L D) ∈
      (completion L D att ord distinct).inducedEdges (oldVertices V W) :=
    (completion L D att ord distinct).mem_inducedEdges.mpr
      ⟨inl_mem_oldVertices _,inl_mem_oldVertices _⟩
  have edgeBij : Function.Bijective
      (fun e : E => (⟨.inl e,edgeMem e⟩ :
        (completion L D att ord distinct).inducedEdges (oldVertices V W))) := by
    constructor
    · intro a b h
      exact Sum.inl.inj (congrArg Subtype.val h)
    · rintro ⟨x,hx⟩
      have ends := (completion L D att ord distinct).mem_inducedEdges.mp hx
      rcases x with e | o | ms
      · exact ⟨e,rfl⟩
      · exact (inr_notMem_oldVertices _ ends.1).elim
      · exact (inr_notMem_oldVertices _ ends.2).elim
  refine ⟨Equiv.ofBijective _ vertexBij,Equiv.ofBijective _ edgeBij,?_⟩
  apply Multigraph.ext_ends
  intro f
  obtain ⟨e,rfl⟩ := edgeBij.2 f
  change ((Equiv.ofBijective _ vertexBij) (L.ends ((Equiv.ofBijective _ edgeBij).symm
    ((Equiv.ofBijective _ edgeBij) e))).1,
    (Equiv.ofBijective _ vertexBij) (L.ends ((Equiv.ofBijective _ edgeBij).symm
      ((Equiv.ofBijective _ edgeBij) e))).2) = _
  rw [Equiv.symm_apply_apply]
  rfl

end Overfull.V64
