import Overfull.CirculationLoad
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Overfull.PackingConstants

/-! Choosing the cube and its request capacities for Lemma 5.2. -/

namespace Overfull.FormalCirculation.Parameters

open Overfull.Cube Overfull.FormalCirculation.Endpoints
open scoped Classical

/-- Distribute a finite vertex set over the points of the cube, retaining the
position in each fiber. -/
theorem group_vertices {V : Type} [Fintype V] (k b : ℕ)
    (h : Fintype.card V ≤ 2^k*b) :
    ∃ g : V → Point k, ∃ pos : V → Fin b, Function.Injective (fun v => (g v,pos v)) := by
  classical
  have hc : Fintype.card V ≤ Fintype.card (Point k × Fin b) := by
    simpa [point_card] using h
  let f := (Fintype.equivFin V).toEmbedding.trans
    ((Fin.castLEEmb hc).trans (Fintype.equivFin (Point k × Fin b)).symm.toEmbedding)
  exact ⟨fun v => (f v).1, fun v => (f v).2, f.injective⟩

/-- A group of at most b vertices with at most d requests per vertex
receives at most bd requests, including parallel requests. -/
theorem grouped_requests {E V P : Type} [Fintype E] {b d : ℕ} (endpoint : E → V)
    (g : V → P) (pos : V → Fin b) (inj : Function.Injective (fun v => (g v,pos v)))
    (h : ∀ v, Fintype.card {e // endpoint e=v} ≤ d) (p : P) :
    Fintype.card {e // g (endpoint e)=p} ≤ b*d := by
  classical
  let index (v : V) := (Fintype.equivFin {e // endpoint e=v}).toEmbedding.trans (Fin.castLEEmb (h v))
  let code (e : {e // g (endpoint e)=p}) : Fin b × Fin d :=
    (pos (endpoint e.val), index (endpoint e.val) ⟨e.val,rfl⟩)
  have hc : Function.Injective code := by
    rintro ⟨e,he⟩ ⟨f,hf⟩ eq
    obtain ⟨hp,hi⟩ := Prod.mk.inj eq
    have hv : endpoint e=endpoint f := inj (Prod.ext (he.trans hf.symm) hp)
    have hh (u v : V) (i : {e // endpoint e=u}) (j : {e // endpoint e=v})
        (same : u=v) (bits : index u i=index v j) : i.val=j.val := by
      subst v
      exact congrArg Subtype.val ((index u).injective bits)
    exact Subtype.ext (hh _ _ ⟨e,rfl⟩ ⟨f,rfl⟩ hv hi)
  simpa using Fintype.card_le_of_injective code hc

/-- Select a dyadic cube and bound the request capacity using only the order
and the maximum degree. No rounding of the maximum permitted degree upwards
is necessary. -/
theorem choose_cube {m : ℕ} (hm : 1 ≤ m) {β : ℝ} (hβ : 0<β) (small : β<1) :
    ∃ k b : ℕ, 4*m ≤ 2^k*b ∧
      b*⌊(m:ℝ)^(1-β)⌋₊ ≤ 32*2^k ∧
      ((2^k : ℕ) : ℝ) ≤ (m:ℝ)^(1-β/2) := by
  let x : ℝ := (m:ℝ)^(1-β/2)
  let y : ℝ := (m:ℝ)^(1-β)
  have one : (1:ℝ) ≤ m := by exact_mod_cast hm
  have mp : (0:ℝ)<m := by linarith
  have xp : 1 ≤ x := Real.one_le_rpow one (by linarith)
  have yp : 0 ≤ y := Real.rpow_nonneg mp.le _
  have yx : y ≤ x := Real.rpow_le_rpow_of_exponent_le one (by linarith)
  have product : (m:ℝ)*y=x*x := by
    dsimp only [x,y]
    calc
      _ = (m:ℝ)^((1:ℝ)+(1-β)) := by rw [Real.rpow_add mp,Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add mp]; congr 1; ring
  let n := ⌊x⌋₊
  have np : n ≠ 0 := Nat.ne_of_gt (Nat.floor_pos.mpr xp)
  let k := n.log2
  let N := 2^k
  have Np : 0<N := Nat.pow_pos (by decide)
  have low : (N:ℝ) ≤ x :=
    (show (N:ℝ) ≤ n by exact_mod_cast Nat.log2_self_le np).trans (Nat.floor_le (by linarith))
  have upperN : n < 2*N := by
    have := (Nat.log2_lt np).mp (Nat.lt_succ_self n.log2)
    simpa only [pow_succ,N,k,Nat.mul_comm] using this
  have high : x ≤ 2*(N:ℝ) := by
    have h := Nat.lt_floor_add_one x
    have hn : n+1 ≤ 2*N := upperN
    have hr : (n:ℝ)+1 ≤ 2*(N:ℝ) := by exact_mod_cast hn
    exact h.le.trans hr
  let b := 4*m/N+1
  have loB : 4*m ≤ N*b := by
    have h := Nat.mod_add_div (4*m) N
    have lt := Nat.mod_lt (4*m) Np
    dsimp only [b]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hiB : b*N ≤ 4*m+N := by
    dsimp only [b]
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  refine ⟨k,b,loB,?_,low⟩
  have hB : (b:ℝ)*N ≤ 4*(m:ℝ)+N := by exact_mod_cast hiB
  have hN : (0:ℝ)<N := by exact_mod_cast Np
  have hy := Nat.floor_le yp
  have h1 := mul_le_mul_of_nonneg_right hB yp
  have h2 := mul_le_mul_of_nonneg_left hy (mul_nonneg (Nat.cast_nonneg b) hN.le)
  have h3 := mul_self_le_mul_self (by positivity : 0 ≤ x) high
  have h4 := mul_le_mul_of_nonneg_left (yx.trans high) hN.le
  have bound : (b:ℝ)*(⌊y⌋₊:ℕ) ≤ 32*(N:ℝ) := by
    apply le_of_mul_le_mul_right _ hN
    nlinarith only [h1,h2,h3,h4,product,sq_nonneg (N:ℝ)]
  exact_mod_cast bound

end Overfull.FormalCirculation.Parameters
