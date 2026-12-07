import Overfull.V69PaletteExpansion
import Mathlib.Combinatorics.Hall.Finite

/-! A bounded-degree bipartite graph with two permanent and two optional
blocks, as in v69, Lemma 5.2. -/

namespace Overfull.V69.Palette.Template
open Finset
open scoped Classical

variable {V A B : Type*} [Fintype V] [DecidableEq V]

/-- False denotes the permanent copy, true the optional copy, of each index. -/
def retained (S : Finset V) : Finset (Bool × V) :=
  univ.map ⟨fun v => (false,v),fun _ _ h => congrArg Prod.snd h⟩ ∪
    S.map ⟨fun v => (true,v),fun _ _ h => congrArg Prod.snd h⟩

theorem permanent (S : Finset V) (x : V) : (false,x) ∈ retained S := by
  apply mem_union_left
  exact mem_map.mpr ⟨x,mem_univ _,rfl⟩

theorem card_retained (S : Finset V) : (retained S).card = Fintype.card V + S.card := by
  unfold retained
  rw [card_union_of_disjoint,card_map,card_map,card_univ]
  apply disjoint_left.mpr
  intro p hl hr
  obtain ⟨x,_,rfl⟩ := mem_map.mp hl
  obtain ⟨y,_,eq⟩ := mem_map.mp hr
  exact Bool.noConfusion (congrArg Prod.fst eq)

def projection (S : Finset (Bool × V)) := S.image Prod.snd

omit [Fintype V] in
theorem projection_size (S : Finset (Bool × V)) : S.card ≤ 2*(projection S).card := by
  have sub : S ⊆ univ ×ˢ projection S := fun p hp =>
    mem_product.mpr ⟨mem_univ _,mem_image_of_mem Prod.snd hp⟩
  simpa using card_le_card sub

private theorem matching_of_holes [Fintype A] [Fintype B] (rel : A → B → Prop)
    (equal : Fintype.card A = Fintype.card B)
    (holes : ∀ X : Finset A, ∀ Y : Finset B, (∀ x ∈ X, ∀ y ∈ Y, ¬rel x y) →
      X.card + Y.card ≤ Fintype.card B) :
    ∃ f : A ≃ B, ∀ x, rel x (f x) := by
  let N (x : A) := univ.filter (rel x)
  have hall (X : Finset A) : X.card ≤ (X.biUnion N).card := by
    let Y := (X.biUnion N)ᶜ
    have H := holes X Y (fun x hx y hy adj =>
      (mem_compl.mp hy) (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,adj⟩⟩))
    rw [show Y.card = Fintype.card B - (X.biUnion N).card from card_compl _] at H
    have := (X.biUnion N).card_le_univ
    omega
  obtain ⟨f,inj,yes⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,equal⟩),
    fun x => (mem_filter.mp (yes x)).2⟩

variable {s : ℕ}

noncomputable def links (π : Draws s) (x : Fin s) :=
  univ.image (fun i => π i x) ∪ univ.image (fun i => (π i).symm x)

theorem links_mem (π : Draws s) (x y : Fin s) :
    y ∈ links π x ↔ (∃ i, π i x = y) ∨ ∃ i, π i y = x := by
  simp only [links,mem_union,mem_image,mem_univ,true_and,Equiv.symm_apply_eq]
  exact or_congr_right (exists_congr (fun _ => eq_comm))

theorem links_card (π : Draws s) (x : Fin s) : (links π x).card ≤ 128 := by
  apply (card_union_le _ _).trans
  have size : (univ : Finset (Fin 64)).card = 64 := by simp
  exact Nat.add_le_add (card_image_le.trans_eq size) (card_image_le.trans_eq size)

noncomputable def graph (π : Draws s) (u v : Bool × Fin s) := v.2 ∈ links π u.2

private theorem symmetry (π : Draws s) (u v : Bool × Fin s) : graph π u v ↔ graph π v u := by
  simp only [graph,links_mem,or_comm]

private theorem degree (π : Draws s) (u : Bool × Fin s) :
    (univ.filter (graph π u)).card ≤ 256 := by
  have sub : (univ.filter (graph π u)) ⊆ univ ×ˢ links π u.2 := by
    intro p hp
    exact mem_product.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩
  have H := card_le_card sub
  simp only [card_product,card_univ,Fintype.card_bool] at H
  have := links_card π u.2
  omega

private theorem small_side (π : Draws s)
    (expand : ∀ X, 4*X.card ≤ s → 2*X.card ≤ (images π X).card)
    (X Y : Finset (Bool × Fin s)) (B : Finset (Fin s)) (inside : Y ⊆ retained B)
    (hole : ∀ x ∈ X, ∀ y ∈ Y, ¬graph π x y) (small : 4*(projection X).card ≤ s) :
    X.card + Y.card ≤ (retained B).card := by
  let Z := (images π (projection X)).map
    (⟨fun i => (false,i),fun _ _ h => congrArg Prod.snd h⟩ : Fin s ↪ Bool × Fin s)
  have sub : Z ⊆ retained B := by
    intro p hp
    obtain ⟨u,_,rfl⟩ := mem_map.mp hp
    exact permanent B u
  have dis : Disjoint Z Y := by
    apply disjoint_left.mpr
    intro p hp hy
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hp
    obtain ⟨i,_,hu⟩ := mem_biUnion.mp hu
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact hole x hx _ hy ((links_mem π _ _).mpr (Or.inl ⟨i,rfl⟩))
  have card : Z.card = (images π (projection X)).card := card_map ..
  have H := card_le_card (union_subset sub inside)
  rw [card_union_of_disjoint dis,card] at H
  have E := expand _ small
  have P := projection_size X
  omega

/-- Each part is `Bool × Fin s`. The false copies form the permanent block
and the true copies form the optional block. The perfect matching is an
actual bijection between the two retained vertex sets using graph edges. -/
theorem matching_template :
    ∃ k : ℕ, 0 < k ∧ ∀ s : ℕ, 0 < s →
      ∃ Q : (Bool × Fin s) → (Bool × Fin s) → Prop,
        (∀ x, (univ.filter (Q x)).card ≤ k) ∧ (∀ y, (univ.filter (fun x => Q x y)).card ≤ k) ∧
        ∀ A B : Finset (Fin s), A.card = B.card →
          ∃ f : retained A ≃ retained B, ∀ x, Q x.val (f x).val := by
  refine ⟨256,by decide,?_⟩
  intro s hs
  obtain ⟨π,expand,join⟩ := expanding_matchings s hs
  refine ⟨graph π,degree π,?_,?_⟩
  · intro y
    simpa only [symmetry π _ y] using degree π y
  · intro A B eq
    have same : (retained A).card = (retained B).card := by simp [card_retained,eq]
    apply matching_of_holes (A := retained A) (B := retained B)
      (fun x y => graph π x.val y.val) (by simpa only [Fintype.card_coe] using same)
    intro X Y hole
    let X' := X.image Subtype.val
    let Y' := Y.image Subtype.val
    have hx : X' ⊆ retained A := by intro x h; obtain ⟨u,_,rfl⟩ := mem_image.mp h; exact u.property
    have hy : Y' ⊆ retained B := by intro y h; obtain ⟨v,_,rfl⟩ := mem_image.mp h; exact v.property
    have avoid : ∀ x ∈ X', ∀ y ∈ Y', ¬graph π x y := by
      intro x hx y hy
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      exact hole u hu v hv
    have cx : X'.card = X.card := card_image_of_injective _ Subtype.val_injective
    have cy : Y'.card = Y.card := card_image_of_injective _ Subtype.val_injective
    rw [Fintype.card_coe,← cx,← cy]
    by_cases small : 4*(projection X').card ≤ s
    · exact small_side π expand X' Y' B hy avoid small
    by_cases tiny : 4*(projection Y').card ≤ s
    · simpa only [same,Nat.add_comm] using small_side π expand Y' X' A hx
        (fun y hY x hX yes => avoid x hX y hY ((symmetry π x y).mpr yes)) tiny
    obtain ⟨i,x,hx',hy'⟩ := join _ _ (by omega : s < 4*(projection X').card)
      (by omega : s < 4*(projection Y').card)
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx'
    obtain ⟨v,hv,eq'⟩ := mem_image.mp hy'
    exact False.elim (avoid u hu v hv ((links_mem π _ _).mpr (Or.inl ⟨i,eq'.symm⟩)))

end Overfull.V69.Palette.Template
