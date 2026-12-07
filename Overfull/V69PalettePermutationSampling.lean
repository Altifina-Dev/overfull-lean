import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sampling perfect matchings without replacement for the matching template. -/

namespace Overfull.V69.Palette.Template
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every pair of equally large subsets lies in the same permutation orbit. -/
theorem permutation_between (A B : Finset V) (size : A.card = B.card) :
    ∃ π : Equiv.Perm V, A.map π.toEmbedding = B := by
  let e := A.equivOfCardEq size
  have hc : Fintype.card {v : V // v ∉ A} = Fintype.card {v : V // v ∉ B} := by
    simp only [Fintype.card_subtype_compl,Fintype.card_coe,size]
  let f := Fintype.equivOfCardEq hc
  let π := Equiv.subtypeCongr e f
  have on (x : A) : π x = e x := by
    simp [π,Equiv.subtypeCongr]
  refine ⟨π,?_⟩
  apply eq_of_subset_of_card_le _ (by simp [size])
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
  exact on ⟨x,hx⟩ ▸ (e ⟨x,hx⟩).property

noncomputable def imageFiber (A B : Finset V) :=
  univ.filter (fun π : Equiv.Perm V => A.map π.toEmbedding = B)

theorem fiber_card (A B : Finset V) (size : A.card = B.card) :
    (imageFiber A A).card = (imageFiber A B).card := by
  obtain ⟨σ,hσ⟩ := permutation_between A B size
  apply card_bij (fun π _ => π.trans σ)
  · intro π hπ
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    calc
      _ = (A.map π.toEmbedding).map σ.toEmbedding := (map_map ..).symm
      _ = _ := by rw [(mem_filter.mp hπ).2,hσ]
  · intro p _ q _ eq
    ext x
    exact σ.injective (congrArg (fun r : Equiv.Perm V => r x) eq)
  · intro π hπ
    refine ⟨π.trans σ.symm,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · have h := congrArg (Finset.map σ.symm.toEmbedding) (mem_filter.mp hπ).2
      rw [←hσ,map_map,map_map] at h
      simpa using h
    · ext x
      exact σ.apply_symm_apply _

noncomputable def inside (A Y : Finset V) : Finset (Equiv.Perm V) :=
  univ.filter (fun π => A.map π.toEmbedding ⊆ Y)

/-- Double counting the image of a fixed subset in the permutation space. -/
theorem inside_card (A Y : Finset V) :
    (inside A Y).card = Y.card.choose A.card * (imageFiber A A).card := by
  let P (π : Equiv.Perm V) := A.map π.toEmbedding
  have fibers := sum_card_fiberwise_eq_card_filter (univ : Finset (Equiv.Perm V)) (Y.powersetCard A.card) P
  have eq : (univ.filter (fun π => P π ∈ Y.powersetCard A.card)) = inside A Y := by
    ext π
    simp [P,inside,mem_powersetCard]
  rw [← eq,← fibers]
  have term B (hB : B ∈ Y.powersetCard A.card) :
      (univ.filter (fun π => P π = B)).card = (imageFiber A A).card :=
    (fiber_card A B (mem_powersetCard.mp hB).2.symm).symm
  simp only [sum_congr rfl term,sum_const,card_powersetCard,smul_eq_mul]

private theorem falling_ratio (y s : ℕ) (ys : y ≤ s) (x : ℕ) :
    y.descFactorial x * s^x ≤ s.descFactorial x * y^x := by
  induction x with
  | zero => simp
  | succ x ih =>
    have step : (y-x)*s ≤ (s-x)*y := by
      by_cases xy : x ≤ y
      · have xs := xy.trans ys
        have h := Nat.mul_le_mul_right x ys
        nlinarith only [h,Nat.sub_add_cancel xy,Nat.sub_add_cancel xs,
          congrArg (fun t => t*s) (Nat.sub_add_cancel xy),
          congrArg (fun t => t*y) (Nat.sub_add_cancel xs)]
      · simp [(by omega : y-x=0)]
    simp only [Nat.descFactorial_succ,pow_succ]
    calc
      _ = ((y-x)*s)*(y.descFactorial x*s^x) := by ring
      _ ≤ ((s-x)*y)*(s.descFactorial x*y^x) := Nat.mul_le_mul step ih
      _ = _ := by ring

private theorem choose_ratio (y s : ℕ) (ys : y ≤ s) (x : ℕ) :
    y.choose x * s^x ≤ s.choose x * y^x := by
  have h := falling_ratio y s ys x
  simp only [Nat.descFactorial_eq_factorial_mul_choose,Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h x.factorial_pos

/-- A fixed subset lands inside `Y` with probability at most
`(|Y| / |V|)^|A|` under a uniform permutation. -/
theorem one_draw [Nonempty V] (A Y : Finset V) :
    ((inside A Y).card : ℝ) / Fintype.card (Equiv.Perm V) ≤
      ((Y.card : ℝ)/Fintype.card V)^A.card := by
  have all : inside A univ = univ := by ext; simp [inside]
  have total := inside_card A univ
  rw [all,card_univ,card_univ] at total
  have vp : (0:ℝ) < Fintype.card V := by exact_mod_cast (Fintype.card_pos (α := V))
  have pp : (0:ℝ) < Fintype.card (Equiv.Perm V) := by exact_mod_cast (Fintype.card_pos (α := Equiv.Perm V))
  rw [div_pow,div_le_div_iff₀ pp (pow_pos vp _)]
  exact_mod_cast (show (inside A Y).card * Fintype.card V^A.card ≤
      Y.card^A.card * Fintype.card (Equiv.Perm V) by
    rw [inside_card,total]
    calc
      _ = ((imageFiber A A).card) * (Y.card.choose A.card * Fintype.card V^A.card) := by ring
      _ ≤ ((imageFiber A A).card) * ((Fintype.card V).choose A.card * Y.card^A.card) :=
        Nat.mul_le_mul_left _ (choose_ratio _ _ Y.card_le_univ _)
      _ = _ := by ring)

/-- Independent matchings give the corresponding product estimate. -/
theorem repeated_draws [Nonempty V] (A Y : Finset V) (h : ℕ) :
    ((Fintype.piFinset (fun _ : Fin h => inside A Y)).card : ℝ) /
        (Fintype.card (Fin h → Equiv.Perm V) : ℝ) ≤
      ((Y.card : ℝ)/Fintype.card V)^(A.card*h) := by
  simp only [Fintype.card_piFinset_const,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    ←div_pow,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (one_draw A Y) _

end Overfull.V69.Palette.Template
