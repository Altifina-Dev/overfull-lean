import Overfull.V69PaletteCirculationRequests
import Mathlib.Tactic.Ring

/-! Equality of the two directions on every auxiliary link after the
request and routing triangles have been selected. -/

namespace Overfull.V69.Palette.Circulation
open Finset
open scoped Classical

variable {E V G I : Type*}

private theorem group_sum [Fintype G] [DecidableEq G] (S : Finset E) (q : E → G) (f : G → ℤ) :
    ∑ e ∈ S, f (q e) = ∑ x, ((S.filter (fun e => q e = x)).card:ℤ)*f x := by
  rw [← sum_fiberwise S q (fun e => f (q e))]
  apply sum_congr rfl
  intro x _
  rw [sum_congr rfl (fun e he => congrArg f (mem_filter.mp he).2)]
  simp

private theorem labeled_sum [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq I]
    (S : Finset E) (c : E → I) (q : E → G)
    (f : I → G → ℤ) : ∑ e ∈ S, f (c e) (q e) =
      ∑ i, ∑ x, (((S.filter (fun e => c e=i)).filter (fun e => q e=x)).card:ℤ)*f i x := by
  rw [←sum_fiberwise S c (fun e => f (c e) (q e))]
  apply sum_congr rfl; intro i _
  rw [sum_congr rfl (fun e he => congrArg (fun j => f j (q e)) (mem_filter.mp he).2)]
  exact group_sum _ _ _

abbrev Vertices (V G I : Type*) := V ⊕ (G ⊕ I)

def original (v : V) : Vertices V G I := .inl v
def group (x : G) : Vertices V G I := .inr (.inl x)
def label (i : I) : Vertices V G I := .inr (.inr i)

/-- The eight private arcs in the three triangles on a single request.
The ninth arc is the original arc of the oriented graph. -/
def requestCost (F : Vertices V G I → Vertices V G I → ℤ)
    (t h : E → V) (g : V → G) (c : E → I) (e : E) :=
  F (original (h e)) (label (c e)) + F (label (c e)) (original (t e)) +
    F (original (h e)) (group (g (h e))) + F (group (g (h e))) (label (c e)) +
    F (label (c e)) (original (h e)) + F (group (g (t e))) (original (t e)) +
    F (original (t e)) (label (c e)) + F (label (c e)) (group (g (t e)))

/-- The three arcs of a triangle on an oriented group pair and a label. -/
def routeCost (F : Vertices V G I → Vertices V G I → ℤ) (i : I) (x y : G) :=
  F (group x) (group y) + F (group y) (label i) + F (label i) (group x)

private theorem test_routes [Fintype I] [Fintype G] (M : I → G → G → ℕ)
    (symm : ∀ x y, ∑ i, M i x y = ∑ i, M i y x)
    (F : Vertices V G I → Vertices V G I → ℤ) (skew : ∀ x y, F x y = -F y x) :
    (∑ i, ∑ x, ∑ y, (M i x y:ℤ)*routeCost F i x y) =
      ∑ i, ∑ x, (((∑ y, M i y x : ℕ):ℤ) - (∑ y, M i x y : ℕ))*F (group x) (label i) := by
  have H : ∑ i, ∑ x, ∑ y, (M i x y:ℤ)*F (group x) (group y) = 0 := by
    let B (x y : G) := ((∑ i, M i x y : ℕ):ℤ)*F (group x) (group y)
    have grouped : (∑ i, ∑ x, ∑ y, (M i x y:ℤ)*F (group x) (group y)) = ∑ x, ∑ y, B x y := by
      rw [sum_comm]
      apply sum_congr rfl; intro x _
      rw [sum_comm]
      simp only [B,Nat.cast_sum,←sum_mul]
    rw [grouped]
    have neg (x y : G) : B x y = -B y x := by
      dsimp [B]
      rw [symm x y,skew (group x) (group y),mul_neg]
    have h : (∑ x, ∑ y, B x y) = -(∑ x, ∑ y, B x y) := calc
      _ = ∑ x, ∑ y, -B y x := sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => neg x y))
      _ = _ := by simp only [sum_neg_distrib]; rw [sum_comm]
    omega
  simp only [routeCost,mul_add,sum_add_distrib,H,zero_add]
  rw [←sum_add_distrib]
  apply sum_congr rfl; intro i _
  rw [sum_comm (f := fun x y => (M i x y:ℤ)*F (group y) (label i))]
  simp only [←sum_mul,←sum_add_distrib,Nat.cast_sum]
  apply sum_congr rfl; intro x _
  rw [skew (label i) (group x)]
  ring

variable [Fintype E] [Fintype V] {k s r : ℕ}

/-- The same selection works simultaneously for every skew test on ordered
pairs. Testing by the signed indicator of a pair gives equality of the
numbers of private arcs used in its two directions. -/
theorem balanced_selection (T : Templates k s) (t h : E → V) (g : V → Fin s) (c : E → Fin r)
    (proper : ∀ e f, c e=c f → (g (h e)=g (h f) ∨ g (t e)=g (t f)) → e=f)
    (S : Finset E) (bal : ∀ v, (S.filter (fun e => h e=v)).card = (S.filter (fun e => t e=v)).card) :
    ∃ M : Fin r → Fin s → Fin s → ℕ, (∀ i x y, M i x y ≤ 4) ∧
      (∀ i x y, x≠y → 0 < M i x y → y ∈ T.neighbors x) ∧
      ∀ F : Vertices V (Fin s) (Fin r) → Vertices V (Fin s) (Fin r) → ℤ,
        (∀ x y, F x y = -F y x) →
        (∑ e ∈ S, requestCost F t h g c e) + ∑ i, ∑ x, ∑ y, (M i x y:ℤ)*routeCost F i x y = 0 := by
  obtain ⟨M,cap,mirror,net,adj⟩ := balanced_requests T t h g c proper S bal
  refine ⟨M,cap,adj,?_⟩
  intro F skew
  let f (i : Fin r) (x : Fin s) := F (group x) (label i)
  let a (v : V) := F (original v) (group (g v))
  have raw (e : E) : requestCost F t h g c e =
      (a (h e) - a (t e)) + (f (c e) (g (h e)) - f (c e) (g (t e))) := by
    dsimp [requestCost,a,f]
    rw [skew (label (c e)) (original (t e)),skew (label (c e)) (original (h e)),
      skew (group (g (t e))) (original (t e)),skew (label (c e)) (group (g (t e)))]
    ring
  have old : ∑ e ∈ S, a (h e) = ∑ e ∈ S, a (t e) := by
    rw [group_sum S h a,group_sum S t a]; simp only [bal]
  simp only [raw,sum_add_distrib,sum_sub_distrib,old,sub_self,zero_add]
  rw [labeled_sum S c (fun e => g (h e)) f,labeled_sum S c (fun e => g (t e)) f,test_routes M mirror F skew]
  change (∑ _, _) - (∑ _, _) + ∑ i, ∑ x, _ * f i x = 0
  simp only [←sum_sub_distrib,←sum_add_distrib,←sub_mul,←add_mul]
  apply sum_eq_zero; intro i _
  apply sum_eq_zero; intro x _
  have N := net i x
  have Z := congrArg (fun n : ℕ => (n:ℤ)) N
  push_cast at Z
  push_cast
  apply mul_eq_zero_of_left
  omega

end Overfull.V69.Palette.Circulation
