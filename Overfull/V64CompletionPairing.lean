import Overfull.V64CompletionComponents
import Overfull.V64CutCounts

/-! The pairs of missing incidences in the proof of Lemma 7.2, for the whole
graph. The missing incidences of each component are paired with at most one
left over, and the old vertices of each pair are joined by a path so that
paths of distinct pairs share no edge. The paths are used through one
consequence: a vertex set separates at most as many pairs as it has
crossing edges. -/

namespace Overfull.V64.Multigraph

open Finset SimpleGraph
open scoped Classical

/-- Walks that pairwise share no edge cross a vertex set on distinct edges:
the pairs with exactly one end in `X` are at most as many as the copies
crossing `X`. -/
theorem split_pairs_le_boundary {V E P : Type*} [Fintype V] [Fintype E] [Fintype P]
    (L : Multigraph V E) (H : SimpleGraph V)
    (edge : ∀ x y, H.Adj x y → ∃ e : E, L.ends e = (x,y) ∨ L.ends e = (y,x))
    (a b : P → V) (W : ∀ p, H.Walk (a p) (b p))
    (disjoint : ∀ ⦃p p'⦄, p ≠ p' → ∀ e ∈ (W p).edges, e ∉ (W p').edges) (X : Finset V) :
    (univ.filter fun p => (a p ∈ X ∧ b p ∉ X) ∨ (a p ∉ X ∧ b p ∈ X)).card ≤
      (L.boundaryEdges X).card := by
  have cross : ∀ p, ((a p ∈ X ∧ b p ∉ X) ∨ (a p ∉ X ∧ b p ∈ X)) →
      ∃ (e : E) (x y : V), s(x,y) ∈ (W p).edges ∧ x ∈ X ∧ y ∉ X ∧
        (L.ends e = (x,y) ∨ L.ends e = (y,x)) := by
    intro p hp
    rcases hp with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · obtain ⟨d,hd,inX,outX⟩ := (W p).exists_boundary_dart (X : Set V) ha hb
      obtain ⟨e,he⟩ := edge d.fst d.snd d.adj
      exact ⟨e,d.fst,d.snd,List.mem_map.mpr ⟨d,hd,rfl⟩,inX,outX,he⟩
    · obtain ⟨d,hd,inX,outX⟩ := (W p).reverse.exists_boundary_dart (X : Set V) hb ha
      obtain ⟨e,he⟩ := edge d.fst d.snd d.adj
      have mem : s(d.fst,d.snd) ∈ (W p).reverse.edges := List.mem_map.mpr ⟨d,hd,rfl⟩
      rw [Walk.edges_reverse,List.mem_reverse] at mem
      exact ⟨e,d.fst,d.snd,mem,inX,outX,he⟩
  choose ε x y onWalk inX outX ends using cross
  obtain ⟨F,hF⟩ : ∃ F : Finset P, F = univ.filter fun p =>
      (a p ∈ X ∧ b p ∉ X) ∨ (a p ∉ X ∧ b p ∈ X) := ⟨_,rfl⟩
  rw [← hF,← Fintype.card_coe,← Fintype.card_coe]
  have memF : ∀ q : P, q ∈ F → (a q ∈ X ∧ b q ∉ X) ∨ (a q ∉ X ∧ b q ∈ X) := by
    intro q hq
    rw [hF] at hq
    exact (mem_filter.mp hq).2
  have split (p : F) : (a p.val ∈ X ∧ b p.val ∉ X) ∨ (a p.val ∉ X ∧ b p.val ∈ X) :=
    memF p.val p.property
  have inBoundary (p : F) : ε p.val (split p) ∈ L.boundaryEdges X := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,(L.crosses_iff_ends X _).mpr ?_⟩
    rcases ends p.val (split p) with h | h
    · rw [h]
      exact ⟨Or.inl (inX p.val (split p)),fun both => outX p.val (split p) both.2⟩
    · rw [h]
      exact ⟨Or.inr (inX p.val (split p)),fun both => outX p.val (split p) both.1⟩
  apply Fintype.card_le_of_injective
    (fun p : F => (⟨ε p.val (split p),inBoundary p⟩ : L.boundaryEdges X))
  intro p p' same
  have eq : ε p.val (split p) = ε p'.val (split p') := congrArg Subtype.val same
  apply Subtype.ext
  by_contra ne
  have common : s(x p.val (split p),y p.val (split p)) =
      s(x p'.val (split p'),y p'.val (split p')) := by
    have e1 := ends p.val (split p)
    have e2 := ends p'.val (split p')
    rw [eq] at e1
    rw [Sym2.eq_iff]
    rcases e1 with h1 | h1 <;> rcases e2 with h2 | h2
    · have h := h1.symm.trans h2
      exact Or.inl ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
    · have h := h1.symm.trans h2
      exact Or.inr ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
    · have h := h1.symm.trans h2
      exact Or.inr ⟨congrArg Prod.snd h,congrArg Prod.fst h⟩
    · have h := h1.symm.trans h2
      exact Or.inl ⟨congrArg Prod.snd h,congrArg Prod.fst h⟩
  apply disjoint ne _ (onWalk p.val (split p))
  rw [common]
  exact onWalk p'.val (split p')

variable {V E : Type} [Fintype V] [Fintype E] (L : Multigraph V E)

/-- The pairing of the missing incidences of the whole graph: every missing
incidence is one end of a pair or a single one, there are at most `t`
single ones, and a vertex set separates at most as many pairs as it has
crossing copies. -/
theorem exists_pairing {D t : ℕ} (hD : 0 < D) (feasible : L.Feasible D)
    (defBound : L.deficiency D ≤ t * D) :
    ∃ (Pair Single : Type) (_ : Fintype Pair) (_ : Fintype Single)
      (e : (Pair × Bool) ⊕ Single ≃ (Σ v : V, Fin (D - L.degree v))),
      Fintype.card Single ≤ t ∧
      ∀ X : Finset V, (univ.filter fun p : Pair =>
        ((e (.inl (p,false))).1 ∈ X ∧ (e (.inl (p,true))).1 ∉ X) ∨
        ((e (.inl (p,false))).1 ∉ X ∧ (e (.inl (p,true))).1 ∈ X)).card ≤
        (L.boundaryEdges X).card := by
  have h := fun c : L.bundleSupport.ConnectedComponent => L.pair_missing_in_component D c
  dsimp only at h
  choose π w _ disjoint using h
  let σ : ((Σ c : L.bundleSupport.ConnectedComponent, Fin (L.componentDeficit D c / 2)) × Bool) ⊕
      (Σ c : L.bundleSupport.ConnectedComponent, Fin (L.componentDeficit D c % 2)) ≃
      Σ c : L.bundleSupport.ConnectedComponent,
        (Fin (L.componentDeficit D c % 2) ⊕ Fin (L.componentDeficit D c / 2) × Bool) :=
    { toFun := fun u => match u with
        | .inl (p,s) => ⟨p.1,.inr (p.2,s)⟩
        | .inr x => ⟨x.1,.inl x.2⟩
      invFun := fun u => match u with
        | ⟨c,.inl x⟩ => .inr ⟨c,x⟩
        | ⟨c,.inr (k,s)⟩ => .inl (⟨c,k⟩,s)
      left_inv := by
        rintro (⟨p,s⟩ | x) <;> rfl
      right_inv := by
        rintro ⟨c,x | ⟨k,s⟩⟩ <;> rfl }
  let J : (Σ c : L.bundleSupport.ConnectedComponent, L.MissingIn D c) ≃
      Σ v : V, Fin (D - L.degree v) :=
    { toFun := fun u => ⟨u.2.1.val,u.2.2⟩
      invFun := fun u => ⟨L.bundleSupport.connectedComponentMk u.1,
        ⟨⟨u.1,ConnectedComponent.connectedComponentMk_mem⟩,u.2⟩⟩
      left_inv := by
        rintro ⟨c,⟨⟨v,hv⟩,j⟩⟩
        have same : L.bundleSupport.connectedComponentMk v = c := hv
        subst same
        rfl
      right_inv := by
        rintro ⟨v,j⟩
        rfl }
  refine ⟨_,_,inferInstance,inferInstance,σ.trans ((Equiv.sigmaCongrRight π).trans J),?_,?_⟩
  · rw [Fintype.card_sigma]
    have each (c : L.bundleSupport.ConnectedComponent) :
        Fintype.card (Fin (L.componentDeficit D c % 2)) =
          if Odd (L.componentDeficit D c) then 1 else 0 := by
      rw [Fintype.card_fin]
      by_cases odd : Odd (L.componentDeficit D c)
      · rw [ite_eq_left odd]
        exact Nat.odd_iff.mp odd
      · rw [ite_eq_right odd]
        exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp odd)
    rw [sum_congr rfl fun c _ => each c,← card_filter]
    exact L.singleton_component_bound hD feasible defBound
  · intro X
    refine L.split_pairs_le_boundary
      (P := Σ c : L.bundleSupport.ConnectedComponent, Fin (L.componentDeficit D c / 2))
      L.bundleSupport
      (fun x y adj => by
        obtain ⟨e,he⟩ := (L.edge_mem_bundleSupport s(x,y)).mp ((mem_edgeSet _).mpr adj)
        exact ⟨e,(L.unorderedEnds_eq_iff_joins).mp (L.mem_bundle_iff.mp he)⟩)
      (fun p => (π p.1 (.inr (p.2,false))).1.val) (fun p => (π p.1 (.inr (p.2,true))).1.val)
      (fun p => (w p.1 p.2).map p.1.toSimpleGraph_hom) ?_ X
    rintro ⟨c,k⟩ ⟨c',k'⟩ ne ε g1 g2
    have h1 : ε ∈ ((w c k).map c.toSimpleGraph_hom).edges := g1
    have h2 : ε ∈ ((w c' k').map c'.toSimpleGraph_hom).edges := g2
    rw [Walk.edges_map] at h1 h2
    obtain ⟨ε₁,m1,eq1⟩ := List.mem_map.mp h1
    obtain ⟨ε₂,m2,eq2⟩ := List.mem_map.mp h2
    have sameComponent : c = c' := by
      induction ε₁ using Sym2.inductionOn with
      | _ x₁ y₁ =>
        induction ε₂ using Sym2.inductionOn with
        | _ x₂ y₂ =>
          have eq : s(x₁.val,y₁.val) = s(x₂.val,y₂.val) := eq1.trans eq2.symm
          have h1 : L.bundleSupport.connectedComponentMk x₁.val = c := x₁.property
          rcases Sym2.eq_iff.mp eq with ⟨e,_⟩ | ⟨e,_⟩
          · have h2 : L.bundleSupport.connectedComponentMk x₂.val = c' := x₂.property
            rw [← h1,← h2,e]
          · have h2 : L.bundleSupport.connectedComponentMk y₂.val = c' := y₂.property
            rw [← h1,← h2,e]
    subst sameComponent
    have kk : k ≠ k' := fun e => ne (by rw [e])
    have inj := Sym2.map.injective (Subtype.val_injective (p := fun v => v ∈ c))
    have same : ε₁ = ε₂ := inj (eq1.trans eq2.symm)
    rw [same] at m1
    exact disjoint c kk ε₂ m1 m2

end Overfull.V64.Multigraph
