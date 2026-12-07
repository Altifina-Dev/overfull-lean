import Overfull.V69PaletteAbsorberRows
import Overfull.V69PaletteAbsorberPlacement

/-! Initial charges from formal endpoint incidences and subsequent charges
at free vertices give bounds for every prescribed position of a switch. -/

namespace Overfull.V69.Palette.Absorber
open Circulation SimpleGraph Finset PhysicalPieces HostTrails SwitchAssembly
open scoped Classical

variable {V C U E : Type} [Fintype U] [Fintype E] {D : Extension U E} {t h : E → U} {β : ℕ}
variable (H : D.Valid t h β) (old : U ↪ Mark V C) (new : D.W ↪ C)

private theorem union_weight {A B : Type*} (S : Finset A) (f : A → Finset B) (w : B → ℕ) :
    ∑ y ∈ S.biUnion f,w y ≤ ∑ x ∈ S, ∑ y ∈ f x,w y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ne ih =>
    rw [biUnion_insert,sum_insert ne]
    have eq := Finset.sum_union_inter (f := w) (s₁ := f a) (s₂ := s.biUnion f)
    omega

theorem weighted_endpoints [DecidableEq V] [DecidableEq C] {d : ℕ} (bound : ∀ x, incident D x ≤ d) (z : V ⊕ C) :
    (∑ a ∈ univ.filter (fun a : D.A => z ∈ ends (row H old new a).kind), freq D (.inr a)) ≤ 2*d := by
  let node (x : U ⊕ D.W) := (marks old new x).physical
  let fiber := univ.filter (fun x => node x=z)
  let near (x : U ⊕ D.W) := univ.filter (fun a : D.A => Frame.touches x (D.ends (.inr a)))
  let weight (a : D.A) := freq D (.inr a)
  have sub : univ.filter (fun a : D.A => z ∈ ends (row H old new a).kind) ⊆ fiber.biUnion near := by
    intro a ha
    have hit := (mem_filter.mp ha).2
    have src (w : Aux V C) : w.kind.src=w.start.physical := by cases w <;> rfl
    have dst (w : Aux V C) : w.kind.dst=w.finish.physical := by cases w <;> rfl
    rw [ends,mem_insert,mem_singleton,src,dst,(row_ends H old new a).1,(row_ends H old new a).2] at hit
    rcases hit with first | last
    · exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,first.symm⟩,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩⟩
    · exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,last.symm⟩,mem_filter.mpr ⟨mem_univ _,Or.inr rfl⟩⟩
  have two : fiber.card≤2 := by
    convert! fiber_bound old new z using 1
    apply congrArg Finset.card; ext x; simp [fiber,node]
  calc _ ≤ ∑ a ∈ fiber.biUnion near, weight a := sum_le_sum_of_subset sub
       _ ≤ ∑ x ∈ fiber, ∑ a ∈ near x, weight a := union_weight fiber near weight
       _ ≤ ∑ _x ∈ fiber,d := sum_le_sum (fun x _ => (aux_endpoint D x).trans (bound x))
       _ ≤ _ := by simpa using Nat.mul_le_mul_right d two

theorem plain_endpoints [DecidableEq V] [DecidableEq C] {d : ℕ} (bound : ∀ x, incident D x ≤ d) (z : V ⊕ C) :
    (univ.filter (fun a : D.A => z ∈ ends (row H old new a).kind)).card ≤ 2*d := by
  let S := univ.filter (fun a : D.A => z ∈ ends (row H old new a).kind)
  calc _ = ∑ _a ∈ S,1 := by simp [S]
       _ ≤ ∑ a ∈ S, freq D (.inr a) := sum_le_sum (fun a _ => freq_pos D H _)
       _ ≤ _ := weighted_endpoints H old new bound z

theorem weighted_prescribed {X A J : Type*} [DecidableEq X] [DecidableEq A] [Fintype J]
    (arcs : Finset A) (kind : A → Kind X) (xs : A → List X) (pieces : J → Finset A)
    (fixed : J → Finset X) (p q : ℕ)
    (hit : ∀ j z, z ∈ fixed j → ∃ a ∈ arcs, a ∈ pieces j ∧ z ∈ vertices (kind a) (xs a))
    (endBound : ∀ z, (∑ a ∈ arcs.filter (fun a => z∈ends (kind a)),
      (univ.filter (fun j => a∈pieces j)).card) ≤ p)
    (freeBound : ∀ z, loadAt (fun a => (univ.filter (fun j => a∈pieces j)).card) xs arcs z ≤ q)
    (z : X) : (univ.filter (fun j => z∈fixed j)).card ≤ p+q := by
  let S := arcs.filter (fun a => z ∈ vertices (kind a) (xs a))
  let uses (a : A) := univ.filter (fun j => a ∈ pieces j)
  have sub : univ.filter (fun j => z∈fixed j) ⊆ S.biUnion uses := by
    intro j hj
    obtain ⟨a,ha,ij,here⟩ := hit j z (mem_filter.mp hj).2
    exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,here⟩,mem_filter.mpr ⟨mem_univ _,ij⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply le_trans _ (Nat.add_le_add (endBound z) (freeBound z))
  simp only [S,loadAt,sum_filter,←sum_add_distrib]
  apply sum_le_sum; intro a _
  by_cases e : z ∈ ends (kind a) <;> by_cases i : z ∈ xs a <;> simp [e,i,HostTrails.vertices,uses]

end Overfull.V69.Palette.Absorber
