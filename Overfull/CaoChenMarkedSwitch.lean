import Overfull.CaoChenInterchange
import Overfull.CriticalSwitchRows

/-! Kempe changes with prescribed untouched colors and a fixed center. -/
namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing
open scoped Classical
variable {V : Type} {D : ℕ} {G : SimpleGraph V} {c f g : PEC G (Fin D)}

structure Guard (x : V) (C : Finset (Fin D)) (c f : PEC G (Fin D)) : Prop where
  center : ∀ v, f.col x v=c.col x v
  colors : ∀ a∈C, ∀ u v, f.col u v=some a ↔ c.col u v=some a

theorem Guard.refl (x : V) (C : Finset (Fin D)) (c : PEC G (Fin D)) : Guard x C c c :=
  ⟨fun _ => rfl,fun _ _ _ _ => Iff.rfl⟩

theorem Guard.trans {x : V} {C} (h : Guard x C c f) (k : Guard x C f g) : Guard x C c g :=
  ⟨fun v => (k.center v).trans (h.center v),fun a ha u v => (k.colors a ha u v).trans (h.colors a ha u v)⟩

theorem Guard.missing_center {x : V} {C} (h : Guard x C c f) : missing f x=missing c x := by
  ext a
  simp only [mem_missing,PEC.IsFree,h.center]

theorem Guard.free {x : V} {C} (h : Guard x C c f) {a : Fin D} (ha : a∈C) (u : V) :
    f.IsFree u a ↔ c.IsFree u a :=
  ⟨fun h' v use => h' v ((h.colors a ha u v).mpr use),fun h' v use => h' v ((h.colors a ha u v).mp use)⟩

theorem swap_fixed_color (c : PEC G (Fin D)) {a b d : Fin D} (da : d≠a) (db : d≠b) (w u v : V) :
    (c.kempeSwap a b w).col u v=some d ↔ c.col u v=some d := by
  classical
  by_cases reach : (c.kempeGraph a b).Reachable w u
  · rw [swap_on w reach]
    cases k : c.col u v with
    | none => simp
    | some t =>
      simp only [Option.map_some,Option.some.injEq]
      constructor
      · intro eq
        exact (Equiv.swap a b).injective (eq.trans (Equiv.swap_apply_of_ne_of_ne da db).symm)
      · rintro rfl
        exact Equiv.swap_apply_of_ne_of_ne da db
  · rw [swap_off w reach]

theorem guard_swap (c : PEC G (Fin D)) {a b : Fin D} {x w : V} {C : Finset (Fin D)}
    (off : ¬(c.kempeGraph a b).Reachable w x) (ac : a∉C) (bc : b∉C) :
    Guard x C c (c.kempeSwap a b w) :=
  ⟨fun _ => swap_off w off,fun d hd => swap_fixed_color c (a:=a) (b:=b) (d:=d)
    (fun eq => ac (eq ▸ hd)) (fun eq => bc (eq ▸ hd)) w⟩

theorem avoid_marked_components [Fintype V] (c : PEC G (Fin D)) {a b : Fin D} (T S : Finset V)
    (miss : ∀ v∈T, c.IsFree v a) (large : 2*S.card<T.card) :
    ∃ v∈T, ∀ u∈S, ¬(c.kempeGraph a b).Reachable v u := by
  classical
  let A (u : V) := T.filter ((c.kempeGraph a b).Reachable u)
  have cap (u : V) : (A u).card≤2 := two_hits (c:=c) (a:=a) (b:=b) (Function.Embedding.refl V) T u miss
  by_contra! bad
  have sub : T⊆S.biUnion A := by
    intro v hv
    obtain ⟨u,hu,reach⟩ := bad v hv
    exact mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨hv,reach.symm⟩⟩
  have size := (card_le_card sub).trans (card_biUnion_le_card_mul S A 2 (fun u _ => cap u))
  omega

theorem abundant_column {E J : Type*} [Fintype E] [DecidableEq E] (T : Finset J) (A : J → Finset E) (m r : ℕ)
    (dense : ∀ i∈T, m≤(A i).card) (room : r*Fintype.card E<T.card*m) :
    ∃ a : E, r<(T.filter (fun i => a∈A i)).card := by
  classical
  by_contra! no
  have lower : T.card*m≤∑ i∈T, (A i).card := by
    simpa using sum_le_sum (s:=T) (fun i h => dense i h)
  have double : ∑ i∈T, (A i).card = ∑ a, (T.filter fun i => a∈A i).card := by
    symm
    simp only [card_filter]
    rw [sum_comm]
    simp
  have upper := sum_le_sum (s:=(univ : Finset E)) (fun a _ => no a)
  rw [←double] at upper
  simp only [sum_const,card_univ,smul_eq_mul] at upper
  rw [Nat.mul_comm (Fintype.card E) r] at upper
  omega

end Overfull.CaoChen
