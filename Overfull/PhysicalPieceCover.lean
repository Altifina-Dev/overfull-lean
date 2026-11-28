import Overfull.CirculationPieces

/-! Carry the circulation query to actual palette resources and account for
the prescribed vertices used by the subsequent odd path absorbers. -/
namespace Overfull.CirculationPieces
open Overfull.Cube Overfull.FormalCirculation Overfull.FormalCirculation.Endpoints
open Finset SimpleGraph PhysicalPieces SwitchAssembly
open scoped Classical

variable {E U : Type} {V C : Type*} [Fintype E] [Fintype U] {k r : ℕ}
variable (G : SimpleGraph V) (P : V → Finset C)
variable (tail head : E → U) (g : U → Point k) (c : E → Fin r)
variable {M W : ℝ} (ext : Extension tail head g c W M)
variable (oldMark : U → Mark V C) (newColor : Point k ⊕ Label r → C)

include ext in
/-- Every circulation query covers every auxiliary arc and just its specified
original alternatives, in the argument order used by the switch assembler. -/
theorem query (Q : Finset E) (bal : Balanced tail head Q) :
    ∃ active, ExactCover (parts tail head g c) active
      (lifted (univ : Finset (Copy tail head g c)) (Q : Set E)) := by
  obtain ⟨active,inside,unique⟩ := ext.decomposes Q bal
  have on (a : Copy tail head g c ⊕ E) : a∈lifted univ (Q : Set E) ↔
      Sum.elim (Q : Set E) (fun _ => True) (Sum.swap a) := by
    cases a with
    | inl a => exact ⟨fun _ => trivial,fun _ => mem_univ _⟩
    | inr e => rfl
  refine ⟨active,fun j use a ha => (on a).mpr (inside j use ha),?_⟩
  intro a ha
  exact unique (Sum.swap a) ((on a).mp ha)

private theorem support_step {x y : V ⊕ C} (h : (host G P).Adj x y) :
    ∃ a : Resource G C, physical G a=s(x,y) := by
  cases x with
  | inl x =>
    cases y with
    | inl y => exact ⟨.inl ⟨s(x,y),G.mem_edgeSet.mpr h⟩,rfl⟩
    | inr c => exact ⟨.inr (x,c),rfl⟩
  | inr c =>
    cases y with
    | inl y => exact ⟨.inr (y,c),Sym2.eq_swap⟩
    | inr _ => exact False.elim h

private theorem support_trail (x y : V ⊕ C) (xs : List (V ⊕ C))
    (h : HostTrails.Steps (host G P).Adj x xs y) (e : Sym2 (V ⊕ C)) (mem : e∈HostTrails.edges x xs y) :
    ∃ a : Resource G C, physical G a=e := by
  induction xs generalizing x with
  | nil => obtain rfl := List.mem_singleton.mp mem; exact support_step G P h
  | cons z xs ih =>
    rcases List.mem_cons.mp mem with rfl|inside
    · exact support_step G P h.1
    · exact ih _ h.2 inside

variable [DecidableEq V] [DecidableEq C] (A B : Finset V) (D : Finset C)
  {F : Finset (Sym2 (V ⊕ C))} {q : ℕ} {xs : Copy tail head g c → List (V ⊕ C)}

private def oldFor (j : Part tail head g c) : Set E :=
  {e | Sum.inr e∈parts tail head g c j}

/-- The raw resource set defined by the native trails has exactly their
physical edges. This includes original edges and valid colour incidences. -/
theorem auxiliary_image (layout : HostTrails.Layout (host G P) (A.image Sum.inl) (B.image Sum.inl) (D.image Sum.inr)
    (fun i => (row tail head g c oldMark newColor ext i).kind) (listed tail head g c) F q univ xs) :
    let edges := HostTrails.usedEdges (fun i => (row tail head g c oldMark newColor ext i).kind) xs univ
    physical G '' {v : Resource G C | physical G v∈edges}=(edges : Set _) := by
  intro edges
  ext x
  constructor
  · exact fun ⟨_,ha,eq⟩ => eq ▸ ha
  · intro hx
    obtain ⟨i,hi,inside⟩ := mem_biUnion.mp hx
    obtain ⟨a,ha⟩ := support_trail G P _ _ _ (layout.placed i hi).valid x (List.mem_toFinset.mp inside)
    exact ⟨a,show physical G a∈edges from ha.symm ▸ hx,ha⟩

private theorem compare_filter {α : Type*} (p : α → Prop) (s : Finset α) (d₁ d₂ : DecidablePred p) :
    (@Finset.filter α p d₁ s).card≤(@Finset.filter α p d₂ s).card := by
  rw [Subsingleton.elim d₁ d₂]

/-- Every prescribed original or color in the native matching circuits is
charged to at most four occurrences per relevant arc. -/
theorem prescribed_degree (oldInj : Function.Injective oldMark) (newInj : Function.Injective newColor)
    (d : ℕ) (cap : M≤d)
    (layout : HostTrails.Layout (host G P) (A.image Sum.inl) (B.image Sum.inl) (D.image Sum.inr)
      (fun i => (row tail head g c oldMark newColor ext i).kind) (listed tail head g c) F q univ xs)
    (f : Part tail head g c → Circuit G P)
    (foot : ∀ j, (f j).physicalEdges G =
        {x | ∃ a∈parts tail head g c j, x∈replacement (fun i => (row tail head g c oldMark newColor ext i).kind)
          xs (fun e => s((oldMark (tail e)).physical,(oldMark (head e)).physical)) a}) (z : V ⊕ C) :
    (univ.filter (fun j => z∈prescribed ((f j).pairEnds G) (f j).color)).card ≤ 4*(2*d+q) := by
  let e (t : E) := s((oldMark (tail t)).physical,(oldMark (head t)).physical)
  apply charge_from_replacements G f univ (fun i => (row tail head g c oldMark newColor ext i).kind)
    xs (listed tail head g c) (oldFor tail head g c) e (2*d) q (fun _ => subset_univ _)
  · intro j t ht u hu
    have eq := ((ext.original t j).mp ht).symm.trans ((ext.original u j).mp hu)
    exact congrArg Prod.fst (Sum.inl.inj (Sum.inl.inj eq))
  · intro j x hx
    obtain ⟨a,ha,hit⟩ := (foot j ▸ hx : x ∈ {v | ∃ a∈parts tail head g c j,
      v∈replacement (fun i => (row tail head g c oldMark newColor ext i).kind) xs e a})
    cases a with
    | inl i => exact Or.inl ⟨i,mem_filter.mpr ⟨mem_univ _,ha⟩,hit⟩
    | inr t => exact Or.inr ⟨t,ha,(show x=e t from hit).symm⟩
  · exact listed_frequency tail head g c ext
  · exact physical_degree tail head g c oldMark newColor ext oldInj newInj d cap
  · intro x
    exact (compare_filter _ _ _ _).trans (layout.load x)

omit [DecidableEq C] in
/-- Distinct new color labels exist whenever the circulation's order bound
fits in the available palette. -/
theorem assign_colors {N : Type} [Fintype N] (h : Fintype.card N≤D.card) :
    ∃ p : N → C, Function.Injective p ∧ ∀ n, p n∈D := by
  let f := Fintype.equivFin N
  let e := (Fintype.equivFin D).symm
  have le : Fintype.card N≤Fintype.card D := by simpa using h
  let p (n : N) : D := e (Fin.castLE le (f n))
  refine ⟨fun n => (p n).val,?_,fun n => (p n).property⟩
  intro u v eq
  apply f.injective
  exact Fin.ext (congrArg (fun v : Fin (Fintype.card D) => v.val) (e.injective (Subtype.ext eq)))

include ext in
/-- The number of fixed pieces is bounded before a query is chosen. Counting
the incidences of their arcs pays for digons and triangles at once. -/
theorem part_card (d : ℕ) (cap : M≤d) :
    Fintype.card (Part tail head g c)≤4*(Fintype.card (Vertex U k r)*d) := by
  let pred (u : Vertex U k r) (e : Edge tail head g c) :=
    (edgeEnds tail head g c e).1=u ∨ (edgeEnds tail head g c e).2=u
  let inc (u : Vertex U k r) := univ.filter (pred u)
  have degree (u : Vertex U k r) : (inc u).card≤d := by
    have eq : (inc u).card=Load.count (pred u) := by
      rw [Load.count,Nat.card_eq_fintype_card,Fintype.card_subtype]
    rw [eq]
    exact_mod_cast (ext.degree u).trans cap
  have covers : (univ : Finset (Edge tail head g c)) ⊆ univ.biUnion inc := by
    intro e _
    exact mem_biUnion.mpr ⟨_,mem_univ _,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩⟩
  have edges : Fintype.card (Edge tail head g c)≤Fintype.card (Vertex U k r)*d := by
    simpa only [card_univ] using (card_le_card covers).trans (card_biUnion_le_card_mul univ inc d (fun u _ => degree u))
  let occurrences (e : Edge tail head g c) := univ.filter (fun j =>
    e∈family (height k r tail head g c) (distributedTriangle k r tail head g c) j)
  have all : (univ : Finset (Part tail head g c)) ⊆ univ.biUnion occurrences := by
    rintro (t|dg) _
    · obtain ⟨_,_,_,s,_,reach,_⟩ := ext.triangles t
      exact mem_biUnion.mpr ⟨s 0,mem_univ _,mem_filter.mpr ⟨mem_univ _,(reach _).mpr ⟨0,rfl⟩⟩⟩
    · obtain ⟨x,_,_,reach,_,_⟩ := ext.digons dg
      exact mem_biUnion.mpr ⟨x,mem_univ _,mem_filter.mpr ⟨mem_univ _,(reach _).mpr (Or.inl rfl)⟩⟩
  have count := (card_le_card all).trans (card_biUnion_le_card_mul univ occurrences 4 (fun e _ => ext.frequency e))
  rw [card_univ,card_univ,Nat.mul_comm] at count
  exact count.trans (Nat.mul_le_mul_left _ edges)

end Overfull.CirculationPieces
