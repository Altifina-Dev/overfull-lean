import Overfull.V69PaletteAbsorberRealization
import Overfull.V69PaletteAbsorberEndpointCharges

/-! Moving the circulation to actual palette edges, with charges on the
physical vertices prescribed for the switch of each member. -/

namespace Overfull.V69.Palette.Absorber
open Circulation SimpleGraph Finset PhysicalPieces HostTrails SwitchAssembly
open scoped Classical

variable {V C U E : Type} (G : SimpleGraph V) (P : V → Finset C)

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

private theorem trail_vertex {U : Type*} [DecidableEq U] (r : HostTrails.Kind U) (xs : List U)
    {e : Sym2 U} (he : e ∈ HostTrails.edges r.src xs r.dst) {x : U} (hx : x ∈ e) :
    x ∈ HostTrails.vertices r xs := by
  have member (a b : U) (l : List U) (h : e ∈ HostTrails.edges a l b) : x=a ∨ x ∈ l ∨ x=b := by
    induction l generalizing a with
    | nil =>
      have eq : e=s(a,b) := by simpa [HostTrails.edges] using h
      have q := Sym2.mem_iff.mp (eq ▸ hx)
      aesop
    | cons w ws ih =>
      rcases List.mem_cons.mp h with eq | h
      · rcases Sym2.mem_iff.mp (eq ▸ hx) with eq | eq
        · exact Or.inl eq
        · exact Or.inr (Or.inl (List.mem_cons.mpr (Or.inl eq)))
      · rcases ih w h with eq | h | eq
        · exact Or.inr (Or.inl (List.mem_cons.mpr (Or.inl eq)))
        · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h))
        · exact Or.inr (Or.inr eq)
  rcases member _ _ _ he with ha | hm | hb <;> simp_all [HostTrails.vertices,HostTrails.ends]

theorem auxiliary_image {X I : Type*} [DecidableEq V] [DecidableEq C] [DecidableEq X] [Fintype I]
    {A B colors : Finset (V ⊕ C)} {r : X → Kind (V ⊕ C)} {piece : I → Finset X}
    {F : Finset (Sym2 (V ⊕ C))} {q : ℕ} {arcs : Finset X} {xs : X → List (V ⊕ C)}
    (layout : Layout (host G P) A B colors r piece F q arcs xs) :
    physical G '' {v : Resource G C | physical G v ∈ usedEdges r xs arcs}=(usedEdges r xs arcs : Set _) := by
  ext x
  constructor
  · exact fun ⟨_,ha,eq⟩ => eq ▸ ha
  · intro hx
    obtain ⟨i,hi,inside⟩ := mem_biUnion.mp hx
    obtain ⟨a,ha⟩ := support_trail G P _ _ _ (layout.placed i hi).valid x (List.mem_toFinset.mp inside)
    exact ⟨a,show physical G a ∈ usedEdges r xs arcs from ha.symm ▸ hx,ha⟩

variable [Fintype U] [Fintype E] {D : Extension U E} {t h : E → U} {β : ℕ}
variable (H : D.Valid t h β) (old : U ↪ Mark V C) (new : D.W ↪ C)
variable [DecidableEq V] [DecidableEq C]

theorem switch_charges (xs : D.A → List (V ⊕ C)) (f : D.I → Circuit G P)
    (foot : ∀ j, (f j).physicalEdges G =
      {v | ∃ a ∈ part j, v ∈ replacement (fun a => (row H old new a).kind) xs
        (fun e => s((old (t e)).physical,(old (h e)).physical)) a})
    {d q : ℕ} (bound : ∀ x, incident D x ≤ d)
    (free : ∀ z, loadAt (fun a => freq D (.inr a)) xs univ z ≤ q) (z : V ⊕ C) :
    (univ.filter (fun j => z ∈ prescribed ((f j).pairEnds G) (f j).color)).card ≤ 2*d+q := by
  apply weighted_prescribed univ (fun a => (row H old new a).kind) xs (auxIn D) _ (2*d) q _ _ _ z
  · intro j v hv
    obtain ⟨e,he,b,hb,ne,ve,vb⟩ := (f j).two_incident G v hv
    rw [foot j] at he hb
    obtain ⟨a,ha,edgeA⟩ := he
    obtain ⟨a',ha',edgeB⟩ := hb
    cases a with
    | inl a => exact ⟨a,mem_univ _,mem_filter.mpr ⟨mem_univ _,ha⟩,trail_vertex _ _ edgeA ve⟩
    | inr e' =>
      cases a' with
      | inl a => exact ⟨a,mem_univ _,mem_filter.mpr ⟨mem_univ _,ha'⟩,trail_vertex _ _ edgeB vb⟩
      | inr x =>
        have same := one_original H j (x := e') (y := x) ha ha'
        subst x
        exact (ne (edgeA.trans edgeB.symm)).elim
  · intro z
    simpa only [freq_aux] using weighted_endpoints H old new bound z
  · intro z
    simpa only [freq_aux] using free z

include H in
omit [DecidableEq V] [DecidableEq C] in
theorem formal_cover (S : Finset E) (bal : FormalCirculation.Balanced t h S) :
    ∃ choice, ExactCover (part (D := D)) choice (lifted (univ : Finset D.A) (S : Set E)) := by
  have eq (a : E ⊕ D.A) : Sum.elim (fun e => e ∈ S) (fun _ => True) a ↔ Sum.swap a ∈ lifted univ (S : Set E) := by
    rcases a with e|a
    · rfl
    · exact ⟨fun _ => mem_univ _,fun _ => trivial⟩
  have counts (v : U) : (S.filter (fun e => h e=v)).card = (S.filter (fun e => t e=v)).card := by
    exact (bal v).symm
  obtain ⟨choice,sub,cover⟩ := H.covers S counts
  refine ⟨choice,?_,?_⟩
  · intro i hi a ha
    simpa only [Sum.swap_swap] using (eq _).mp (sub i hi ha)
  · intro a ha
    apply cover (Sum.swap a)
    exact (eq _).mpr (by simpa only [Sum.swap_swap] using ha)

end Overfull.V69.Palette.Absorber
