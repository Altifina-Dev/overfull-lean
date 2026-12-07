import Overfull.V64BoundarySelectedCircuits

/-! The coverage parities of the selected colors in the proof of Theorem 4.1
(TeX lines 2610–2614): "Erase all auxiliary edges. Before erasure, each
selected color had even degree at every label; its auxiliary edges
contributed one incidence precisely at each odd label. Thus its remaining
edges have coverage parity `p_j` at each label `j`." -/

namespace Overfull.V64

open Finset ContractCircuit Forbidden ColorCircuits
open scoped Classical

/-- Without marked edges the slack of an edge set is the size of its part in
the edge cut. -/
theorem slack_unmarked {X P E : Type*} (A : System X P E) (F : Finset E) (side : X → Bool) :
    slack A F.val side (fun _ => false) = ((F.filter (Crossing A side)).card : ℤ) := by
  rw [slack_eq_cut]
  have none : (F.filter fun e => Crossing A side e ∧ (fun _ : E => false) e = true) = ∅ := by
    rw [filter_eq_empty_iff]
    intro e _ h
    exact Bool.false_ne_true h.2
  rw [none,card_empty,Nat.cast_zero,mul_zero,sub_zero]

namespace BoundaryData

variable {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E} {k : ℕ}
  {part : V → Option (Fin k)} {a : ℝ} {D : ℕ} {S : BoundaryData G part a D} {r : ℕ}
  {paths : List (Σ x y : G.CombinedLabel part a D, (Crossings.recordGraph S.T₀).Walk x y)}

local notation "𝒬" =>
  Multigraph.augmentedQuotient (crossingGraph S) (final S) (pairOf paths) D

/-- The selected colors on the selected crossing copies: two copies in a
common forbidden part have different colors, and every selected color has
`p_j` modulo two copies with an end at each label `j`. -/
theorem Valid.selected_coloring (h : S.Valid r) (hD : 0 < D) (k5 : k ≤ 5)
    (isPath : ∀ P ∈ paths, P.2.2.IsPath ∧ P.1 ≠ P.2.1)
    (onePath : ∀ s, Sum.inr s ∈ S.T₀ → ∃! P, P ∈ paths ∧ s ∈ P.2.2.edges)
    (oddEnd : ∀ j, S.parity j = 1 → ∃! P, P ∈ paths ∧ (j = P.1 ∨ j = P.2.1))
    (ends : ∀ P ∈ paths, S.parity P.1 = 1 ∧ S.parity P.2.1 = 1)
    (dec : HasDecomposition 𝒬 (S.remainder paths).val) :
    ∃ edgeColor : ↥(S.selected paths) → S.SelectedColor,
      (∀ (e f : ↥(S.selected paths))
        (p : Port (G.CombinedLabel part a D)
          (G.DetachedBoundaryVertex part a D ⊕ PairType paths × Bool)),
        Hits 𝒬 p e.val → Hits 𝒬 p f.val → edgeColor e = edgeColor f → e = f) ∧
      ∀ x ℓ, (univ.filter fun e : ↥(S.selected paths) =>
        edgeColor e = x ∧ Meets 𝒬 ℓ e.val).card % 2 = S.parity ℓ := by
  have distinct : ∀ P ∈ paths, P.1 ≠ P.2.1 := fun P hP => (isPath P hP).2
  obtain ⟨edgeColor,A,legal,auxForm,auxOne,par⟩ :=
    h.selected_circuits k5 isPath onePath oddEnd ends dec
  refine ⟨edgeColor,legal,fun x ℓ => ?_⟩
  -- the auxiliary edges of the color at the label
  have auxCount : ((A x).filter (Meets 𝒬 ℓ)).card = S.parity ℓ := by
    rw [← card_types_meeting hD distinct oddEnd ends ℓ]
    have ex : ∀ t, ∃ n, Sum.inr (t,n) ∈ A x ∧ ∀ n', Sum.inr (t,n') ∈ A x → n' = n :=
      fun t => auxOne x t
    choose nOf hn uniq using ex
    symm
    apply card_bij
      (fun t _ => (Sum.inr (t,nOf t) : ↥S.crossing ⊕ PairType paths × Fin D))
    · intro t ht
      exact mem_filter.mpr ⟨hn t,(mem_filter.mp ht).2⟩
    · intro t _ t' _ eq
      exact (Prod.mk.inj (Sum.inr.inj eq)).1
    · intro e he
      obtain ⟨inA,meets⟩ := mem_filter.mp he
      obtain ⟨t,n,rfl⟩ := auxForm x e inA
      have nn := uniq t n inA
      refine ⟨t,mem_filter.mpr ⟨mem_univ _,meets⟩,?_⟩
      rw [nn]
  -- the copies of the color at the label
  obtain ⟨F,hF⟩ : ∃ F : Finset ↥(S.selected paths),
      F = univ.filter fun e : ↥(S.selected paths) => edgeColor e = x := ⟨_,rfl⟩
  have realCount : ((F.map ⟨Subtype.val,Subtype.val_injective⟩).filter (Meets 𝒬 ℓ)).card =
      (univ.filter fun e : ↥(S.selected paths) => edgeColor e = x ∧ Meets 𝒬 ℓ e.val).card := by
    have eq : (F.map ⟨Subtype.val,Subtype.val_injective⟩).filter (Meets 𝒬 ℓ) =
        (univ.filter fun e : ↥(S.selected paths) =>
          edgeColor e = x ∧ Meets 𝒬 ℓ e.val).map ⟨Subtype.val,Subtype.val_injective⟩ := by
      ext e
      rw [mem_filter,mem_map,mem_map]
      constructor
      · rintro ⟨⟨e',he',rfl⟩,meets⟩
        rw [hF] at he'
        exact ⟨e',mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he').2,meets⟩,rfl⟩
      · rintro ⟨e',he',rfl⟩
        obtain ⟨_,col,meets⟩ := mem_filter.mp he'
        refine ⟨⟨e',?_,rfl⟩,meets⟩
        rw [hF]
        exact mem_filter.mpr ⟨mem_univ _,col⟩
    rw [eq,card_map]
  have p := par x (atLabel ℓ)
  rw [← hF] at p
  have left : slack 𝒬 (F.val.map Subtype.val) (atLabel ℓ) (fun _ => false) =
      (((F.map ⟨Subtype.val,Subtype.val_injective⟩).filter (Crossing 𝒬 (atLabel ℓ))).card : ℤ) :=
    slack_unmarked 𝒬 (F.map ⟨Subtype.val,Subtype.val_injective⟩) (atLabel ℓ)
  rw [left,slack_unmarked,
    filter_congr fun e _ => crossing_atLabel_iff distinct ℓ e,
    filter_congr fun e _ => crossing_atLabel_iff distinct ℓ e,realCount,auxCount] at p
  have lt := parity_lt_two (S := S) ℓ
  omega

end BoundaryData

end Overfull.V64
