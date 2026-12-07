import Overfull.V69PaletteCirculationFrame

/-! Interpretation of the finite list as directed cycles on the actual
arc copies, including the unique triangle through each original arc. -/

namespace Overfull.V69.Palette.Circulation
open Finset
open scoped Classical

def IsTriangle {A X : Type*} (ends : A → X × X) (S : Set A) (p : (X × X) × X) : Prop :=
  p.1.1 ≠ p.1.2 ∧ p.1.2 ≠ p.2 ∧ p.2 ≠ p.1.1 ∧
    ∃ f : Fin 3 ↪ A, Set.range f = S ∧ ∀ j, ends (f j) = side p j

def IsDigon {A X : Type*} (ends : A → X × X) (S : Set A) : Prop :=
  ∃ a b : A, a≠b ∧ (ends a).1 ≠ (ends a).2 ∧ ends b = (ends a).swap ∧ S={a,b}

variable {E V : Type*} {k s r : ℕ} (T : Templates k s)
variable (t h : E → V) (g : V → Fin s) (c : E → Fin r)
variable [Fintype E]
local notation "R" => requestFrame T t h g c
variable (Q : ∀ l, Templates k ((requestFrame T t h g c).span l))

theorem aux_properties (loop : ∀ e,t e≠h e) (a : AuxCopies (R).span) :
    let xy := (R).arcEnds (.inr a)
    xy.1 ≠ xy.2 ∧ (newVertex xy.1 ∨ newVertex xy.2) := by
  obtain ⟨l,z⟩ := a
  have pos : 0 < (R).span l := Nat.zero_lt_of_lt (position z).2.isLt
  have find : ∃ p : (R).Priv, key (R).privateEnds p=l := by
    change 0 < max _ _ at pos
    rcases lt_max_iff.mp pos with left | right
    · obtain ⟨p,hp⟩ := card_pos.mp left
      exact ⟨p,(mem_filter.mp hp).2.1⟩
    · obtain ⟨p,hp⟩ := card_pos.mp right
      exact ⟨p,(mem_filter.mp hp).2.1⟩
  obtain ⟨p,kp⟩ := find
  have eq := direction (R).privateEnds p
  rw [kp] at eq
  have nn := private_distinct T t h g c loop p
  have nw := private_new T t h g c p
  change (ordered l (polarity z)).1 ≠ (ordered l (polarity z)).2 ∧
    (newVertex (ordered l (polarity z)).1 ∨ newVertex (ordered l (polarity z)).2)
  rw [←eq] at nn nw
  cases b : backwards (R).privateEnds p <;> rw [b] at nn nw <;> cases polarity z <;>
    first | exact ⟨nn,nw⟩ | exact ⟨Ne.symm nn,nw.symm⟩

theorem listed_triangle (loop : ∀ e,t e≠h e) (a : Triangles T E r) :
    IsTriangle (R).arcEnds ((R).members (k := k) Q (.inl a)) ((R).corners a) := by
  obtain ⟨ab,bc,ca⟩ := distinct_vertices T t h g c loop a
  let f : Fin 3 ↪ (R).Arc := ⟨fun j => (R).place (a,j),fun _ _ h => congrArg Prod.snd ((R).place_injective h)⟩
  refine ⟨ab,bc,ca,f,?_,fun j => (R).ends_place (a,j)⟩
  ext e
  exact ((R).owner_iff e a).symm

theorem listed_digon (loop : ∀ e,t e≠h e) (d : ListedDigons (k := k) (R).span Q) :
    IsDigon (R).arcEnds ((R).members (k := k) Q (.inr d)) := by
  obtain ⟨l,d⟩ := d
  let a : (R).Arc := .inr ⟨l,.inl d.val.1⟩
  let b : (R).Arc := .inr ⟨l,.inr d.val.2⟩
  have ne : a≠b := by simp [a,b]
  refine ⟨a,b,ne,(aux_properties T t h g c loop ⟨l,.inl d.val.1⟩).1,rfl,?_⟩
  ext e
  constructor
  · rintro ⟨z,hz,rfl⟩
    rcases hz with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨_,Or.inl rfl,rfl⟩
    · exact ⟨_,Or.inr rfl,rfl⟩

theorem contains_original (e : E) (i : Triangles T E r ⊕ ListedDigons (k := k) (R).span Q) :
    Sum.inl e ∈ (R).members (k := k) Q i ↔ i = .inl (.inl (e,0)) := by
  rcases i with a | ⟨l,d⟩
  · change some ((R).origin e).1 = some a ↔ _
    simp [requestFrame,eq_comm]
  · constructor
    · rintro ⟨_,_,wrong⟩; cases wrong
    · intro wrong; cases wrong

theorem listed_exists (a : (R).Arc) : ∃ i, a ∈ (R).members (k := k) Q i := by
  rcases a with e | ⟨l,z⟩
  · exact ⟨_,(contains_original T t h g c Q e _).mpr rfl⟩
  · obtain ⟨d,hz⟩ := digon_exists (Q l) z
    exact ⟨.inr ⟨l,d⟩,z,hz,rfl⟩

end Overfull.V69.Palette.Circulation
