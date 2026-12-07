import Overfull.V69PaletteAbsorberCycles
import Overfull.V69PaletteAbsorberRows

/-! Every member of the circulation template becomes a circuit with at
most five disjoint original edges, with its exact physical footprint. -/

namespace Overfull.V69.Palette.Absorber
open Circulation SimpleGraph Finset PhysicalPieces HostTrails SwitchAssembly CirculationPieces
open scoped Classical

variable {V C U E : Type} [Fintype U] [Fintype E] {D : Extension U E} {t h : E → U} {β : ℕ}
variable (H : D.Valid t h β) (old : U ↪ Mark V C) (new : D.W ↪ C)
variable (G : SimpleGraph V) (P : V → Finset C)
variable (valid : ∀ e, Step G P (old (t e)) (old (h e)))

def part (j : D.I) : Set (D.A ⊕ E) := {a | Sum.swap a ∈ D.listed j}

private def originalStep (e : E) : Old G P := ⟨_,_,valid e⟩

private theorem leftPosition (a : E ⊕ D.A) :
    leftEnd G P (row H old new) (originalStep old G P valid) (Sum.swap a) =
      marks old new (D.ends a).1 := by
  rcases a with e|a
  · rw [H.original]; rfl
  · exact (row_ends H old new a).1

private theorem rightPosition (a : E ⊕ D.A) :
    rightEnd G P (row H old new) (originalStep old G P valid) (Sum.swap a) =
      marks old new (D.ends a).2 := by
  rcases a with e|a
  · rw [H.original]; rfl
  · exact (row_ends H old new a).2

include H in
theorem auxIn_small (j : D.I) : (auxIn D j).card ≤ 3 := by
  let K := (positions H j).some
  let f (a : D.A) : E ⊕ D.A := .inr a
  calc _ ≤ (univ.image K.slot).card := card_le_card_of_injOn f (fun a ha => by
           have hit : f a ∈ Set.range K.slot := K.image.symm ▸ (mem_filter.mp ha).2
           obtain ⟨i,hi⟩ := hit
           exact mem_image.mpr ⟨i,mem_univ _,hi⟩) (fun _ _ _ _ => Sum.inr.inj)
       _ ≤ _ := card_image_le.trans (by simpa using K.short)

variable [DecidableEq V] [DecidableEq C] (A B : Finset V) (colors : Finset C)

include valid in
theorem realize_piece {q : ℕ} {F : Finset (Sym2 (V ⊕ C))} {xs : D.A → List (V ⊕ C)}
    (layout : Layout (host G P) (A.image Sum.inl) (B.image Sum.inl) (colors.image Sum.inr)
      (fun a => (row H old new a).kind) (auxIn D) F q univ xs)
    (allowed : ∀ u, available A B colors (old u)) (range : ∀ w, new w ∈ colors) (j : D.I) :
    ∃ f : Circuit G P, f.size ≤ 5 ∧ f.physicalEdges G =
      {v | ∃ a ∈ part j, v ∈ replacement (fun a => (row H old new a).kind) xs
        (fun e => s((old (t e)).physical,(old (h e)).physical)) a} ∧
      ∀ i, f.originals (i,false) ∈ A ∧ f.originals (i,true) ∈ B := by
  let K := (positions H j).some
  let p := K.slot.trans (Equiv.sumComm _ _).toEmbedding
  have found (a) : a ∈ part j ↔ ∃ z, p z=a := by
    change Sum.swap a ∈ D.listed j ↔ _
    rw [←K.image]
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨z,by change Sum.swap (K.slot z)=a; rw [hz,Sum.swap_swap]⟩
    · rintro ⟨z,rfl⟩
      exact ⟨z,(Sum.swap_swap (K.slot z)).symm⟩
  have used (i) (a : D.A) (hit : p i=.inl a) : a ∈ (univ : Finset D.A) ∧ a ∈ auxIn D j :=
    ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,(found _).mpr ⟨i,hit⟩⟩⟩
  have single (i u) (e f : E) (he : p i=.inr e) (hf : p u=.inr f) : i=u := by
    have eq := one_original H j (x := e) (y := f) ((found _).mpr ⟨i,he⟩) ((found _).mpr ⟨u,hf⟩)
    exact p.injective (he.trans ((congrArg Sum.inr eq).trans hf.symm))
  have glue (i) : rightEnd G P (row H old new) (originalStep old G P valid) (p i) =
      leftEnd G P (row H old new) (originalStep old G P valid) (p (K.next i)) :=
    (rightPosition H old new G P valid _).trans ((congrArg (marks old new) (K.adjacent i)).trans
      (leftPosition H old new G P valid _).symm)
  obtain ⟨f,n,edges,shore⟩ := circuit_of_layout_sided G P A B colors (row H old new) (originalStep old G P valid)
    layout j p K.next used single K.nontrivial glue K.short
  have parts : Set.range p = part j := Set.ext (fun a => (found a).symm)
  rw [parts] at edges
  refine ⟨f,n,edges,shore (fun i => ?_)⟩
  change belongs A B colors (leftEnd G P _ _ (Sum.swap (K.slot i)))
  rw [leftPosition]
  have h := marked_available old new A B colors allowed range (D.ends (K.slot i)).1
  cases eq : marks old new (D.ends (K.slot i)).1 <;> rw [eq] at h <;> exact h

end Overfull.V69.Palette.Absorber
