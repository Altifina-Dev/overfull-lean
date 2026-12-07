import Overfull.V64SplitBundles
import Overfull.Palettes

/-! Combining the colorings of two disjoint edge and color groups and
reading a simple support coloring on its unique physical edge copies. -/

namespace Overfull.V64

open Finset
open scoped Classical

variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I]

def PaletteSupply (G : Multigraph V E) (P : V → Finset I) : Prop :=
  ∃ f : E → I, G.Proper f ∧ ∀ x e, G.Incident x e → f e ∈ P x

def PaletteRealization (G : Multigraph V E) (P : V → Finset I) : Prop :=
  ∃ f : E → I, G.Proper f ∧ ∀ x i, i ∈ P x ↔ ∃ e, G.Incident x e ∧ f e = i

noncomputable def subPalette (P : V → Finset I) (C : Finset I) (x : V) : Finset C :=
  (P x).subtype (· ∈ C)

omit [Fintype V] [Fintype I] in
theorem subPalette_mem (P : V → Finset I) (C : Finset I) (x : V) (c : C) :
    c ∈ subPalette P C x ↔ c.val ∈ P x := by simp [subPalette]

omit [Fintype V] [Fintype I] in
theorem subPalette_card (P : V → Finset I) (C : Finset I) (x : V) :
    (subPalette P C x).card = (C ∩ P x).card := by
  rw [subPalette, card_subtype]
  congr 1
  ext i
  simp [and_comm]

omit [Fintype V] [Fintype I] in
theorem subPalette_missing (P : V → Finset I) (C : Finset I) (x : V) :
    Fintype.card C - (subPalette P C x).card = (C \ P x).card := by
  rw [Fintype.card_coe, subPalette_card]
  have eq := card_sdiff_add_card_inter C (P x)
  omega

omit [Fintype V] [Fintype I] in
theorem realize_of_supply (G : Multigraph V E) (P : V → Finset I)
    (rows : ∀ x, (P x).card = G.degree x) (supply : PaletteSupply G P) : PaletteRealization G P := by
  obtain ⟨f, proper, uses⟩ := supply
  refine ⟨f, proper, fun x i => ?_⟩
  let T := G.incidentEdges x
  have sub : T.image f ⊆ P x := fun z hz => by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hz
    exact uses x e (G.mem_incidentEdges.mp he)
  have eq : T.image f = P x := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [card_image_of_injOn, rows]
    · exact le_rfl
    · exact fun _ he _ he' hf => proper (G.mem_incidentEdges.mp he) (G.mem_incidentEdges.mp he') hf
  rw [← eq, mem_image]
  simp only [T, G.mem_incidentEdges]

omit [Fintype V] in
theorem glue_supplies (G : Multigraph V E) (P : V → Finset I) (F : Finset E) (C : Finset I)
    (left : PaletteSupply (G.onEdges F) (subPalette P C))
    (right : PaletteSupply (G.onEdges Fᶜ) (subPalette P Cᶜ)) :
    PaletteSupply G P := by
  obtain ⟨f, fp, fl⟩ := left
  obtain ⟨g, gp, gl⟩ := right
  let color (e : E) : I := if h : e ∈ F then (f ⟨e,h⟩).val else (g ⟨e, mem_compl.mpr h⟩).val
  have fColor (e : E) (he : e ∈ F) : color e = (f ⟨e,he⟩).val := by simp [color, he]
  have gColor (e : E) (he : e ∉ F) : color e = (g ⟨e,mem_compl.mpr he⟩).val := by simp [color, he]
  have which (e : E) : color e ∈ C ↔ e ∈ F := by
    by_cases h : e ∈ F
    · exact ⟨fun _ => h, fun _ => fColor e h ▸ (f ⟨e,h⟩).property⟩
    · rw [gColor e h]
      exact iff_of_false (mem_compl.mp (g _).property) h
  refine ⟨color, ?_, ?_⟩
  · intro x e e' hx hy eq
    have same : e ∈ F ↔ e' ∈ F := by rw [← which, eq, which]
    by_cases he : e ∈ F
    · have he' := same.mp he
      rw [fColor _ he, fColor _ he'] at eq
      exact congrArg Subtype.val (fp (e := ⟨e,he⟩) (f := ⟨e',he'⟩) hx hy (Subtype.ext eq))
    · have he' := fun h => he (same.mpr h)
      rw [gColor _ he, gColor _ he'] at eq
      exact congrArg Subtype.val (gp (e := ⟨e,mem_compl.mpr he⟩) (f := ⟨e',mem_compl.mpr he'⟩)
        hx hy (Subtype.ext eq))
  · intro x e hx
    by_cases he : e ∈ F
    · rw [fColor _ he]
      exact (subPalette_mem ..).mp (fl x ⟨e,he⟩ hx)
    · rw [gColor _ he]
      exact (subPalette_mem ..).mp (gl x ⟨e,mem_compl.mpr he⟩ hx)

omit [Fintype V] [Fintype I] in
theorem supply_of_simple_support (G : Multigraph V E) (P : V → Finset I) (simple : G.MultiplicityLE 1)
    (f : G.bundleSupport.lineGraph.Coloring I)
    (realizes : Realizes G.bundleSupport (fun x => (P x : Set I)) f) : PaletteSupply G P := by
  let edge (e : E) : G.bundleSupport.edgeSet :=
    ⟨G.unorderedEnds e, (G.edge_mem_bundleSupport _).mpr ⟨e, G.mem_bundle_iff.mpr rfl⟩⟩
  have unique (p : Sym2 V) : (G.bundle p).card ≤ 1 := by
    induction p using Sym2.inductionOn with
    | _ x y => simpa only [G.bundle_mk, Multigraph.multiplicity] using simple x y
  have inj : Function.Injective edge := by
    intro e e' same
    exact card_le_one_iff.mp (unique (G.unorderedEnds e'))
      (G.mem_bundle_iff.mpr (congrArg Subtype.val same)) (G.mem_bundle_iff.mpr rfl)
  refine ⟨fun e => f (edge e), ?_, fun x e he => (realizes x _).mpr
    ⟨edge e, G.incident_iff_mem_unorderedEnds.mp he, rfl⟩⟩
  intro x e e' hx hy eq
  by_contra ne
  have adj := SimpleGraph.lineGraph_adj_iff_exists.mpr
    ⟨inj.ne ne, x, G.incident_iff_mem_unorderedEnds.mp hx, G.incident_iff_mem_unorderedEnds.mp hy⟩
  exact f.valid adj eq

end Overfull.V64
