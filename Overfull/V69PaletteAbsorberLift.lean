import Overfull.V69PaletteCirculationGroups
import Overfull.PhysicalOldDegree
import Mathlib.Analysis.Real.Sqrt

/-! The two alternatives for one physical edge double the degree bound
on the directed lift. Counting both ends at once retains the coefficient
two needed for the explicit absorber parameter in Lemma 5.4. -/

namespace Overfull.V69.Palette.Absorber
open SimpleGraph Finset PhysicalPieces SwitchAssembly
open scoped Classical

variable {V C E U : Type} [Fintype V] [Fintype C] [Fintype E] [Fintype U]
variable [DecidableEq V] [DecidableEq C] (G : SimpleGraph V)

omit [Fintype V] [Fintype C] [Fintype U] in
theorem lift_degrees (t h : E → U) (mark : U → Mark V C) (id : E ↪ Resource G C × Bool)
    (base : Finset (Resource G C)) (ids : ∀ e, (id e).1 ∈ base)
    (projection : ∀ e, s((mark (t e)).physical,(mark (h e)).physical)=physical G (id e).1)
    (loop : ∀ e, t e ≠ h e) :
    Fintype.card E ≤ 2*base.card ∧ ∀ u, Circulation.deg t h u ≤
      2*(base.filter (fun a => (mark u).physical ∈ physical G a)).card := by
  classical
  have count (A : Finset E) (B : Finset (Resource G C)) (inside : ∀ e ∈ A, (id e).1 ∈ B) :
      A.card ≤ 2*B.card := by
    calc _ ≤ (B ×ˢ (univ : Finset Bool)).card := card_le_card_of_injOn id
           (fun e he => mem_product.mpr ⟨inside e he,mem_univ _⟩) id.injective.injOn
         _ = _ := by simp [Nat.mul_comm]
  refine ⟨by simpa using count univ base (fun e _ => ids e),?_⟩
  intro u
  let L := univ.filter (fun e => t e=u)
  let R := univ.filter (fun e => h e=u)
  have dis : Disjoint L R := disjoint_left.mpr (fun e le re =>
    loop e ((mem_filter.mp le).2.trans (mem_filter.mp re).2.symm))
  change L.card+R.card ≤ _
  rw [←card_union_of_disjoint dis]
  apply count
  intro e he
  refine mem_filter.mpr ⟨ids e,?_⟩
  rw [←projection]
  rcases mem_union.mp he with le | re
  · rw [←(mem_filter.mp le).2]; exact Sym2.mem_mk_left _ _
  · rw [←(mem_filter.mp re).2]; exact Sym2.mem_mk_right _ _

omit [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] in
theorem circulation_scale {t h : E → U} {d e : ℕ} (arcs : Fintype.card E ≤ 2*e)
    (degrees : ∀ v, Circulation.deg t h v ≤ 2*d) (β : ℕ) :
    (β:ℝ)*((univ.sup (Circulation.deg t h) : ℕ)+Real.sqrt (Fintype.card E)) ≤
      max 2 (2*(β:ℝ))*((d:ℝ)+Real.sqrt e) := by
  have bound : univ.sup (Circulation.deg t h) ≤ 2*d := Finset.sup_le (fun u _ => degrees u)
  have deg : (↑(univ.sup (Circulation.deg t h)) : ℝ) ≤ 2*(d:ℝ) := by exact_mod_cast bound
  have arc : (Fintype.card E:ℝ) ≤ 2*(e:ℝ) := by exact_mod_cast arcs
  have root : Real.sqrt (Fintype.card E) ≤ 2*Real.sqrt e := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (Fintype.card E) : (0:ℝ)≤_),
      Real.sq_sqrt (Nat.cast_nonneg e : (0:ℝ)≤_),Real.sqrt_nonneg (Fintype.card E : ℝ),Real.sqrt_nonneg (e:ℝ)]
  calc
    _ ≤ (β:ℝ)*(2*(d:ℝ)+2*Real.sqrt e) := mul_le_mul_of_nonneg_left (add_le_add deg root) (by positivity)
    _ = (2*(β:ℝ))*((d:ℝ)+Real.sqrt e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

end Overfull.V69.Palette.Absorber
