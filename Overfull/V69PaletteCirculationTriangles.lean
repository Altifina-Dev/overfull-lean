import Overfull.V69PaletteCirculationSelection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-! The fixed list of request and group triangles, with four private copies
per permitted group direction and label. -/

namespace Overfull.V69.Palette.Circulation
open Finset
open scoped Classical

variable {E V : Type*} {k s r : ℕ} (T : Templates k s)

noncomputable def pairs : Finset (Fin s × Fin s) :=
  univ.filter (fun p => p.1 ≠ p.2 ∧ p.2 ∈ T.neighbors p.1)

abbrev Triangles (E : Type*) (r : ℕ) := (E × Fin 3) ⊕ (Fin r × pairs T × Fin 4)
abbrev U (V : Type*) (s r : ℕ) := Vertices V (Fin s) (Fin r)

def vertices (t h : E → V) (g : V → Fin s) (c : E → Fin r) :
    Triangles T E r → (U V s r × U V s r) × U V s r
  | .inl (e,0) => ((original (t e),original (h e)),label (c e))
  | .inl (e,1) => ((original (h e),group (g (h e))),label (c e))
  | .inl (e,_) => ((group (g (t e)),original (t e)),label (c e))
  | .inr (i,p,_) => ((group p.val.1,group p.val.2),label i)

def side {X : Type*} (p : (X × X) × X) : Fin 3 → X × X
  | 0 => p.1
  | 1 => (p.1.2,p.2)
  | _ => (p.2,p.1.1)

def oldArc : Triangles T E r → Fin 3 → Option E
  | .inl (e,0),0 => some e
  | _,_ => none

def keep (S : Finset E) (M : Fin r → Fin s → Fin s → ℕ) : Triangles T E r → Prop
  | .inl (e,_) => e ∈ S
  | .inr (i,p,j) => j.val < M i p.val.1 p.val.2

theorem distinct_vertices (t h : E → V) (g : V → Fin s) (c : E → Fin r) (loop : ∀ e,t e≠h e)
    (a : Triangles T E r) : let p := vertices T t h g c a
    p.1.1 ≠ p.1.2 ∧ p.1.2 ≠ p.2 ∧ p.2 ≠ p.1.1 := by
  rcases a with ⟨e,j⟩ | ⟨i,p,j⟩
  · fin_cases j <;> simp [vertices,original,group,label,loop]
  · simpa [vertices,group,label] using (mem_filter.mp p.property).2.1

def privateScore (F : U V s r → U V s r → ℤ) (t h : E → V) (g : V → Fin s) (c : E → Fin r)
    (a : Triangles T E r) : ℤ := ∑ j : Fin 3, if (oldArc T a j).isSome then 0 else
        F (side (vertices T t h g c a) j).1 (side (vertices T t h g c a) j).2

private theorem score_request (F : U V s r → U V s r → ℤ) (t h : E → V)
    (g : V → Fin s) (c : E → Fin r) (e : E) :
    (∑ j : Fin 3, privateScore T F t h g c (.inl (e,j))) = requestCost F t h g c e := by
  simp [privateScore,Fin.sum_univ_succ,oldArc,vertices,side,requestCost]
  ring

private theorem score_route (F : U V s r → U V s r → ℤ) (t h : E → V)
    (g : V → Fin s) (c : E → Fin r) (i : Fin r) (p : pairs T) (j : Fin 4) :
    privateScore T F t h g c (.inr (i,p,j)) = routeCost F i p.val.1 p.val.2 := by
  simp [privateScore,Fin.sum_univ_succ,oldArc,vertices,side,routeCost]
  ring

private theorem four_slots (n : ℕ) (cap : n ≤ 4) (x : ℤ) :
    ∑ j : Fin 4, (if j.val < n then x else 0) = (n:ℤ)*x := by
  interval_cases n <;> simp [Fin.sum_univ_succ] <;> ring

variable [Fintype E] [Fintype V]

/-- Selection inside the single fixed family. Every original arc is used
exactly when requested. All selected private arcs have equal signed counts
on opposite directions, simultaneously for every pair of vertices. -/
theorem select_triangles (t h : E → V) (g : V → Fin s) (c : E → Fin r)
    (proper : ∀ e f, c e=c f → (g (h e)=g (h f) ∨ g (t e)=g (t f)) → e=f)
    (S : Finset E) (bal : ∀ v, (S.filter (fun e => h e=v)).card = (S.filter (fun e => t e=v)).card) :
    ∃ chosen : Triangles T E r → Prop, (∀ e, chosen (.inl (e,0)) ↔ e ∈ S) ∧
      ∀ F : U V s r → U V s r → ℤ, (∀ x y, F x y = -F y x) →
        ∑ a, (if chosen a then privateScore T F t h g c a else 0) = 0 := by
  obtain ⟨M,cap,inside,zero⟩ := balanced_selection T t h g c proper S bal
  refine ⟨keep T S M,fun _ => Iff.rfl,?_⟩
  intro F skew
  have allowed (i : Fin r) : (∑ p : pairs T, (M i p.val.1 p.val.2 : ℤ)*routeCost F i p.val.1 p.val.2) =
      ∑ x, ∑ y, (M i x y:ℤ)*routeCost F i x y := by
    rw [sum_coe_sort (pairs T) (fun p => (M i p.1 p.2:ℤ)*routeCost F i p.1 p.2),
      ← Fintype.sum_prod_type' (fun x y => (M i x y:ℤ)*routeCost F i x y)]
    apply sum_subset (subset_univ _)
    rintro ⟨x,y⟩ _ off
    by_cases eq : x=y
    · subst y
      have self := skew (group x) (group x)
      have rev := skew (label i) (group x)
      have z : routeCost F i x x = 0 := by dsimp [routeCost]; omega
      rw [z,mul_zero]
    · have h : ¬0 < M i x y := fun pos => off (mem_filter.mpr ⟨mem_univ _,eq,inside _ _ _ eq pos⟩)
      simp [Nat.eq_zero_of_not_pos h]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,keep,score_route,four_slots _ (cap ..),allowed]
  apply Eq.trans _ (zero F skew)
  congr 1
  calc
    _ = ∑ e, if e ∈ S then requestCost F t h g c e else 0 := by
      apply sum_congr rfl; intro e _
      by_cases he : e ∈ S <;> simp [he,score_request]
    _ = _ := by simp

end Overfull.V69.Palette.Circulation
