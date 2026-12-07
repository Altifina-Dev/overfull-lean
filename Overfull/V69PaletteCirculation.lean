import Overfull.V69PaletteCirculationOriginals
import Overfull.V69PaletteCirculationRawBound
import Overfull.V69PaletteCirculationBounds

/-! The directed circulation template, Lemma 5.3 of v69. Original and
auxiliary arcs have separate labels. Vertices of the extension are the
disjoint union of the original and new vertices. -/

namespace Overfull.V69.Palette.Circulation
open Finset
open scoped Classical

structure Extension (V E : Type) where
  W : Type
  A : Type
  I : Type
  [finiteW : Fintype W]
  [finiteA : Fintype A]
  [finiteI : Fintype I]
  ends : E ⊕ A → (V ⊕ W) × (V ⊕ W)
  listed : I → Set (E ⊕ A)

attribute [instance] Extension.finiteW Extension.finiteA Extension.finiteI

structure Extension.Valid {V E : Type} [Fintype V] [Fintype E] (D : Extension V E)
    (t h : E → V) (β : ℕ) : Prop where
  original : ∀ e, D.ends (.inl e) = (.inl (t e),.inl (h e))
  fresh : ∀ a : D.A, newVertex (D.ends (.inr a)).1 ∨ newVertex (D.ends (.inr a)).2
  size : (Fintype.card D.W : ℝ) ≤ β*((univ.sup (deg t h) : ℕ) + Real.sqrt (Fintype.card E))
  degrees : ∀ x, ((∑ i, (univ.filter (fun a =>
    a ∈ D.listed i ∧ Frame.touches x (D.ends a))).card : ℕ) : ℝ) ≤
    β*((univ.sup (deg t h) : ℕ) + Real.sqrt (Fintype.card E))
  cycle : ∀ i, (∃ p, IsTriangle D.ends (D.listed i) p) ∨ IsDigon D.ends (D.listed i)
  occurs : ∀ a, ∃ i, a ∈ D.listed i
  frequency : ∀ a, (univ.filter (fun i => a ∈ D.listed i)).card ≤ β
  uniqueOriginal : ∀ e, ∃! i, Sum.inl e ∈ D.listed i
  third : ∀ e i, Sum.inl e ∈ D.listed i → ∃ w : D.W,
    IsTriangle D.ends (D.listed i) ((.inl (t e),.inl (h e)),.inr w)
  other : ∀ i, (∀ e : E, Sum.inl e ∉ D.listed i) → atMostOneOld D.ends (D.listed i)
  covers : ∀ S : Finset E, (∀ v, (S.filter (fun e => h e=v)).card = (S.filter (fun e => t e=v)).card) →
    ∃ choice, ExactCover D.listed choice (Sum.elim (fun e => e ∈ S) (fun _ => True))

private def emptyExtension {V E : Type} [IsEmpty E] : Extension V E where
  W := Fin 0
  A := Fin 0
  I := Fin 0
  ends := Sum.elim isEmptyElim Fin.elim0
  listed := Fin.elim0

private theorem empty_valid {V E : Type} [Fintype E] [Fintype V] [IsEmpty E] (t h : E → V) (β : ℕ) :
    (emptyExtension (V := V) (E := E)).Valid t h β where
  original e := isEmptyElim e
  fresh a := a.elim0
  size := by
    change (Fintype.card (Fin 0) : ℝ) ≤ _
    rw [Fintype.card_fin,Nat.cast_zero]
    positivity
  degrees := by
    intro x
    have : IsEmpty (emptyExtension (V := V) (E := E)).I := inferInstanceAs (IsEmpty (Fin 0))
    rw [Finset.univ_eq_empty,Finset.sum_empty,Nat.cast_zero]
    positivity
  cycle i := i.elim0
  occurs a := by rcases a with x|y; exact isEmptyElim x; exact y.elim0
  frequency a := by rcases a with x|y; exact isEmptyElim x; exact y.elim0
  uniqueOriginal e := isEmptyElim e
  third e := isEmptyElim e
  other i := i.elim0
  covers S _ := ⟨fun _ => False,fun _ n => n.elim,fun a _ => by
    rcases a with x|y; exact isEmptyElim x; exact y.elim0⟩

private theorem nonempty_valid {V E : Type} [Fintype V] [Fintype E] (t h : E → V) (loop : ∀ e,t e≠h e)
    {k : ℕ} (T : ∀ n, Templates k n) (pos : 0 < Fintype.card E) :
    ∃ D : Extension V E, D.Valid t h (beta k) := by
  classical
  let d := univ.sup (deg t h)
  let s := (Fintype.card E).sqrt+1
  let r := 2*Fintype.card E/s+d
  have cap (v : V) : deg t h v ≤ d := Finset.le_sup (mem_univ _)
  obtain ⟨g,c,grouped,proper⟩ := request_labels t h (s := s) (Nat.succ_pos _) cap
  let R := requestFrame (T s) t h g c
  let Q (l) := T (R.span l)
  let D : Extension V E := {
    W := Fin s ⊕ Fin r
    A := AuxCopies R.span
    I := Triangles (T s) E r ⊕ ListedDigons (k := k) R.span Q
    ends := R.arcEnds
    listed := R.members (k := k) Q }
  have cb := circulation_bounds k d (Fintype.card E) pos
  refine ⟨D,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e; rfl
  · exact fun a => (aux_properties (T s) t h g c loop a).2
  · simpa only [D,Fintype.card_sum,Fintype.card_fin] using cb.1
  · intro x
    apply le_trans _ cb.2
    exact_mod_cast (R.listed_degree Q x).trans
      (Nat.mul_le_mul_left _ (request_raw_degree (T s) t h g c x cap grouped proper))
  · rintro (a|a)
    · exact Or.inl ⟨_,listed_triangle (T s) t h g c Q loop a⟩
    · exact Or.inr (listed_digon (T s) t h g c Q loop a)
  · exact listed_exists (T s) t h g c Q
  · intro a
    apply (frequency R.span Q R.owner a).trans
    unfold beta
    nlinarith
  · intro e
    exact ⟨_,(contains_original (T s) t h g c Q e _).mpr rfl,fun _ => (contains_original (T s) t h g c Q e _).mp⟩
  · intro e i belongs
    obtain rfl := (contains_original (T s) t h g c Q e i).mp belongs
    exact ⟨.inr (c e),listed_triangle (T s) t h g c Q loop (.inl (e,0))⟩
  · exact other_one_old (T s) t h g c Q loop
  · exact request_exact_cover (T s) t h g c Q loop proper

/-- All three conclusions of the circulation lemma, simultaneously for
every balanced subgraph of a given loopless directed graph. -/
theorem circulation : ∃ β : ℕ, 0<β ∧ ∀ (V E : Type) [Fintype V] [Fintype E]
    (t h : E → V), (∀ e, t e ≠ h e) → ∃ D : Extension V E, D.Valid t h β := by
  obtain ⟨k,_,⟨T⟩⟩ := templates_exist
  refine ⟨beta k,by dsimp [beta]; positivity,?_⟩
  intro V E _ _ t h loop
  rcases Nat.eq_zero_or_pos (Fintype.card E) with zero | pos
  · let : IsEmpty E := Fintype.card_eq_zero_iff.mp zero
    exact ⟨_,empty_valid t h _⟩
  · exact nonempty_valid t h loop T pos

end Overfull.V69.Palette.Circulation
