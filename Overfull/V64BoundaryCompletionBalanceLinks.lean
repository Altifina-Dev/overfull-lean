import Overfull.V64Balance
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Balancing the color classes before the large links are restored, in the
completion of the proof of Theorem 4.1 (TeX lines 2662–2672). Lemma 2.1 is
applied with `p = 0` and `h = k` to the coloring of the detached graph. -/

namespace Overfull.V64

open Finset
open scoped Classical

namespace Multigraph

variable {W E : Type*} [Fintype W] [Fintype E]

/-- **Balancing before the restoration of the links** (TeX lines 2662–2672).
"Apply Lemma 2.1 with `p = 0`, `h = k`, and `U` fixed, to the coloring of
`J*`, with the `k` sets corresponding to `V_1,…,V_k`, where each detached end
stays in the set of its original recipient in `G`. The proper coloring
retains the parities and coverage of `U`, and its class sizes differ by at
most `k ≤ 5`. The smallest class has size at most the average `e(J)/Δ`, and
every class exceeds its size by at most five. Thus each class has at most
`e(J)/Δ + 5` edges."

`Js` is the detached graph, whose edge copies are those of `J`, and `lab`
gives the set of every vertex: `none` for `U` and `some i` for `V_i` with the
detached ends of its recipients. Lemma 2.1 requires that all colors have the
same coverage parity on each set (`sameParity`). -/
theorem balance_before_restoration {k D : ℕ} (hk : k ≤ 5) (hD : 0 < D) (Js : Multigraph W E)
    (lab : W → Option (Fin k)) (c : E → Fin D) (proper : Js.Proper c)
    (coversU : ∀ w, lab w = none → ∀ x, ∃ e, Js.Incident w e ∧ c e = x)
    (sameParity : ∀ i x y, Js.coverCount c x (fun w => lab w = some i) % 2 =
      Js.coverCount c y (fun w => lab w = some i) % 2) :
    ∃ c' : E → Fin D, Js.Proper c' ∧
      (∀ w, lab w = none → ∀ x, ∃ e, Js.Incident w e ∧ c' e = x) ∧
      (∀ i x, Js.coverCount c' x (fun w => lab w = some i) % 2 =
        Js.coverCount c x (fun w => lab w = some i) % 2) ∧
      (∀ x y, (univ.filter fun e => c' e = x).card ≤ (univ.filter fun e => c' e = y).card + k) ∧
      ∀ x, ((univ.filter fun e => c' e = x).card : ℝ) ≤ (Fintype.card E : ℝ) / D + 5 := by
  obtain ⟨part,hpart⟩ : ∃ part : W → Option ((Fin 0 × Bool) ⊕ Fin k),
      part = fun w => (lab w).map Sum.inr := ⟨_,rfl⟩
  have partEq (w : W) : part w = (lab w).map Sum.inr := by
    rw [hpart]
  have partNone (w : W) : part w = none ↔ lab w = none := by
    rw [partEq]
    cases lab w <;> simp
  have partSome (w : W) (i : Fin k) : part w = some (.inr i) ↔ lab w = some i := by
    rw [partEq]
    cases lab w <;> simp
  obtain ⟨c',proper',covers',_,plain',_,sizes'⟩ := balance_color_classes Js c proper part
    (fun w pw x => coversU w ((partNone w).mp pw) x) (fun i => i.elim0)
    (fun i x y => by
      rw [Js.coverCount_congr c x (fun w => partSome w i),
        Js.coverCount_congr c y (fun w => partSome w i)]
      exact sameParity i x y)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
  have sizes (x y : Fin D) :
      (univ.filter fun e => c' e = x).card ≤ (univ.filter fun e => c' e = y).card + k := by
    have h := sizes' x y
    omega
  refine ⟨c',proper',fun w pw x => covers' w ((partNone w).mpr pw) x,fun i x => ?_,sizes,
    fun x => ?_⟩
  · have h := plain' i x
    rw [Js.coverCount_congr c' x (fun w => partSome w i),
      Js.coverCount_congr c x (fun w => partSome w i)] at h
    exact h
  · -- the smallest class has at most the average size
    have total : Fintype.card E = ∑ y : Fin D, (univ.filter fun e => c' e = y).card := by
      rw [← card_univ]
      exact card_eq_sum_card_fiberwise fun e _ => mem_univ (c' e)
    have nat : D * (univ.filter fun e => c' e = x).card ≤ Fintype.card E + 5 * D := by
      have sum := sum_le_sum (s := (univ : Finset (Fin D))) (fun y _ => sizes x y)
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_add_distrib,sum_const,card_univ,
        Fintype.card_fin,smul_eq_mul,← total] at sum
      have five : D * k ≤ D * 5 := Nat.mul_le_mul_left D hk
      omega
    have Dpos : (0 : ℝ) < D := by exact_mod_cast hD
    have real : (D : ℝ) * ((univ.filter fun e => c' e = x).card : ℝ) ≤
        (Fintype.card E : ℝ) + 5 * D := by exact_mod_cast nat
    have form : (Fintype.card E : ℝ) / D + 5 = ((Fintype.card E : ℝ) + 5 * D) / D := by
      field_simp
    rw [form,le_div_iff₀ Dpos]
    linarith

end Multigraph

end Overfull.V64
