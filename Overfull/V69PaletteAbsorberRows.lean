import Overfull.V69PaletteAbsorberIncidences
import Overfull.CirculationPieces

/-! Mapping at most two formal vertices to a physical vertex and choosing
the corresponding five directed types of replacement trail. -/

namespace Overfull.V69.Palette.Absorber
open Circulation SimpleGraph Finset PhysicalPieces HostTrails CirculationPieces
open scoped Classical

variable {V C U E W : Type}

def marks (old : U → Mark V C) (new : W → C) : U ⊕ W → Mark V C :=
  Sum.elim old (fun n => .c (new n))

private def code (a : Mark V C) : (V ⊕ C) × Bool :=
  match a with
  | .a v => (.inl v,false)
  | .b v => (.inl v,true)
  | .c c => (.inr c,false)

private theorem fiberCode (old : U ↪ Mark V C) (new : W ↪ C) :
    ∃ f : U ⊕ W ↪ (V ⊕ C) × Bool, ∀ x,(f x).1 = (marks old new x).physical := by
  let f : U ⊕ W → (V ⊕ C) × Bool := Sum.elim (fun u => code (old u)) (fun w => (.inr (new w),true))
  have CInj : Function.Injective (code (V:=V) (C:=C)) := by rintro (x|x|x) (y|y|y) eq <;> simp_all [code]
  have sep (a : Mark V C) (c : C) : code a ≠ (.inr c,true) := by cases a <;> simp [code]
  refine ⟨⟨f,?_⟩,?_⟩
  · rintro (u|w) (v|z) eq
    · exact congrArg Sum.inl (old.injective (CInj eq))
    · exact (sep (old u) (new z) eq).elim
    · exact (sep (old v) (new w) eq.symm).elim
    · exact congrArg Sum.inr (new.injective (Sum.inr.inj (congrArg Prod.fst eq)))
  · rintro (u|n)
    · change (code (old u)).1=(old u).physical
      cases old u <;> rfl
    · rfl

theorem fiber_bound [Fintype U] [Fintype W] (old : U ↪ Mark V C) (new : W ↪ C) (z : V ⊕ C) :
    (univ.filter (fun x => (marks old new x).physical=z)).card ≤ 2 := by
  obtain ⟨f,eq⟩ := fiberCode old new
  apply le_trans _ (show (univ : Finset Bool).card≤2 by decide)
  apply card_le_card_of_injOn (fun x => (f x).2) (fun _ _ => mem_univ _)
  intro x hx y hy same
  exact f.injective (Prod.ext ((eq x).trans (((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm).trans (eq y).symm)) same)

variable [Fintype U] [Fintype E] {D : Extension U E} {t h : E → U} {β : ℕ}
variable (H : D.Valid t h β) (old : U ↪ Mark V C) (new : D.W ↪ C)

include H in
private theorem row_choice (a : D.A) : ∃ w : Aux V C,
    w.start=marks old new (D.ends (.inr a)).1 ∧ w.finish=marks old new (D.ends (.inr a)).2 := by
  have fresh {x : U ⊕ D.W} (hx : newVertex x) : (marks old new x).phase = .c := by
    rcases x with u|w
    · exact hx.elim
    · rfl
  have endColor := (H.fresh a).imp fresh fresh
  generalize he : marks old new (D.ends (.inr a)).1=x at *
  generalize hf : marks old new (D.ends (.inr a)).2=y at *
  cases x with
  | a v =>
    cases y with
    | a _ | b _ => simp [Mark.phase] at endColor
    | c d => exact ⟨.ac v d,rfl,rfl⟩
  | b v =>
    cases y with
    | a _ | b _ => simp [Mark.phase] at endColor
    | c d => exact ⟨.bc v d,rfl,rfl⟩
  | c d =>
    cases y with
    | a v => exact ⟨.ca d v,rfl,rfl⟩
    | b v => exact ⟨.cb d v,rfl,rfl⟩
    | c c => exact ⟨.cc d c,rfl,rfl⟩

noncomputable def row (a : D.A) : Aux V C := (row_choice H old new a).choose

theorem row_ends (a : D.A) : (row H old new a).start=marks old new (D.ends (.inr a)).1 ∧
    (row H old new a).finish=marks old new (D.ends (.inr a)).2 := (row_choice H old new a).choose_spec

omit [Fintype U] [Fintype E] in
theorem marked_available (A B : Finset V) (cols : Finset C)
    (allowed : ∀ u, available A B cols (old u)) (range : ∀ x, new x ∈ cols) :
    ∀ x, available A B cols (marks old new x) := by
  rintro (u|w)
  · exact allowed u
  · exact range w

theorem valid_row [DecidableEq V] [DecidableEq C] (A B : Finset V) (cols : Finset C) (allowed : ∀ u, available A B cols (old u))
    (range : ∀ x, new x ∈ cols) (a : D.A) :
    (row H old new a).kind.valid (A.image Sum.inl) (B.image Sum.inl) (cols.image Sum.inr) := by
  let w := row H old new a
  have start : available A B cols w.start := (row_ends H old new a).1 ▸ marked_available old new A B cols allowed range _
  have finish : available A B cols w.finish := (row_ends H old new a).2 ▸ marked_available old new A B cols allowed range _
  change w.kind.valid _ _ _
  have fits (u : Aux V C) (a : available A B cols u.start) (b : available A B cols u.finish) :
      u.kind.valid (A.image Sum.inl) (B.image Sum.inl) (cols.image Sum.inr) := by
    cases u <;> exact ⟨mem_image_of_mem _ a,mem_image_of_mem _ b⟩
  exact fits w start finish

end Overfull.V69.Palette.Absorber
