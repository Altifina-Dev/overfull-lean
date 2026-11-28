import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-! The two deterministic coloring reductions in §§2 and 5. The triangle on
an original edge `e` and a color `c` is represented by the pair `(e,c)`. -/

namespace Overfull

variable {V C : Type*} (G : SimpleGraph V)

/-- At each original vertex, the set of colors used by the coloring is its palette. -/
def Realizes (P : V → Set C) (f : G.lineGraph.Coloring C) : Prop :=
  ∀ v c, c ∈ P v ↔ ∃ e : G.edgeSet, v ∈ (e : Sym2 V) ∧ f e = c

/-- A triangle decomposition in the augmented graph of §5. Its two kinds of
edges are original edges and vertex--color pairs. The three conditions express
legality, exact coverage of the original edges and exact coverage of the prescribed pairs. -/
structure PaletteDecomposition (P : V → Set C) where
  triangle : G.edgeSet → C → Prop
  allowed : ∀ {e c}, triangle e c → ∀ v ∈ (e : Sym2 V), c ∈ P v
  original : ∀ e, ∃! c, triangle e c
  requested : ∀ v c, c ∈ P v → ∃! e : G.edgeSet, v ∈ (e : Sym2 V) ∧ triangle e c

theorem palette_decomposition_iff (P : V → Set C) :
    Nonempty (PaletteDecomposition G P) ↔ ∃ f : G.lineGraph.Coloring C, Realizes G P f := by
  classical
  constructor
  · rintro ⟨T⟩
    let color (e : G.edgeSet) : C := Classical.choose (T.original e).exists
    have used (e : G.edgeSet) : T.triangle e (color e) :=
      Classical.choose_spec (T.original e).exists
    let f : G.lineGraph.Coloring C := SimpleGraph.Coloring.mk color (by
      intro e e' adj same
      obtain ⟨hne, v, hv, hv'⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp adj
      have h := T.requested v (color e') (T.allowed (used e') v hv')
      exact hne (h.unique ⟨hv, same ▸ used e⟩ ⟨hv', used e'⟩))
    refine ⟨f, ?_⟩
    intro v c
    constructor
    · intro hc
      obtain ⟨e, hv, h⟩ := (T.requested v c hc).exists
      exact ⟨e, hv, (T.original e).unique (used e) h⟩
    · rintro ⟨e, hv, rfl⟩
      exact T.allowed (used e) v hv
  · rintro ⟨f, hf⟩
    refine ⟨{ triangle := fun e c => f e = c
              allowed := ?_
              original := fun e => ⟨f e, rfl, fun c hc => hc.symm⟩
              requested := ?_ }⟩
    · rintro e c rfl v hv
      exact (hf v (f e)).mpr ⟨e, hv, rfl⟩
    · intro v c hc
      obtain ⟨e, hv, h⟩ := (hf v c).mp hc
      refine ⟨e, ⟨hv, h⟩, ?_⟩
      rintro e' ⟨hv', h'⟩
      by_contra hne
      exact f.valid (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne, v, hv', hv⟩) (h'.trans h.symm)

/-- Glue the coloring of the boundary to the colorings of the interiors
(§2.2, Step 3). Edge sets may meet at vertices. Only palettes at a common
vertex of different pieces have to be disjoint. -/
theorem colorable_of_piece_colorings {ι : Type*} {k : ℕ}
    (part : G.edgeSet → ι) (palette : ι → V → Set (Fin k))
    (localColor : ∀ i, { e // part e = i } → Fin k)
    (localProper : ∀ i (e e' : { e // part e = i }),
      G.lineGraph.Adj e.val e'.val → localColor i e ≠ localColor i e')
    (uses : ∀ i (e : { e // part e = i }) v, v ∈ (e.val : Sym2 V) →
      localColor i e ∈ palette i v)
    (separate : ∀ i j, i ≠ j → ∀ v, Disjoint (palette i v) (palette j v)) :
    G.lineGraph.Colorable k := by
  let f (e : G.edgeSet) := localColor (part e) ⟨e, rfl⟩
  have eval (i : ι) (e : G.edgeSet) (h : part e = i) : f e = localColor i ⟨e, h⟩ := by
    subst i
    rfl
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro e e' adj same
  by_cases h : part e = part e'
  · apply localProper (part e') ⟨e, h⟩ ⟨e', rfl⟩ adj
    exact (eval _ e h).symm.trans same
  · obtain ⟨_, v, hv, hv'⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp adj
    have h₁ : f e ∈ palette (part e) v := uses _ ⟨e, rfl⟩ v hv
    have h₂ : f e' ∈ palette (part e') v := uses _ ⟨e', rfl⟩ v hv'
    exact Set.disjoint_left.mp (separate _ _ h v) h₁ (same ▸ h₂)

end Overfull
