import Overfull.V64GeneralClass
import Overfull.V64AttachmentBoundsEndpoint
import Overfull.V64SharpEndpointTheorem

/-! The two endpoint orders and all three parts of Theorem 1.4 with a
common order threshold, including the existence of exact endpoint examples. -/

namespace Overfull.V64

open Finset
open scoped Classical

theorem endpoint_structure_of_edmonds (edmonds : EdmondsMatchingPolytopeTheorem)
    (eight : PlantholtEight) (nine : PlantholtTipnisNine) (ten : PlantholtTipnisTen) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ {D r : ℕ} (hr : 0 < r) {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E},
      n₀ ≤ Fintype.card V → 0 < D → G.Feasible D → G.MultiplicityLE r → ¬ G.Colorable D →
      (Fintype.card V = 4*evenOrder D r hr+1 ∨ Fintype.card V = 4*evenOrder D r hr+2) →
      G.EndpointStructure D r (evenOrder D r hr) := by
  obtain ⟨N,pos,general⟩ := general_structure_of_edmonds edmonds eight nine ten (1/2) (by norm_num) (by norm_num)
  refine ⟨max N 130,pos.trans_le (le_max_left _ _),?_⟩
  intro D r hr V E _ _ G big hd feasible cap bad endpoint
  let q := evenOrder D r hr
  have nUpper : Fintype.card V ≤ 4*q+2 := by change _ ≤ 4*evenOrder D r hr+2; omega
  have nLower : 130 ≤ Fintype.card V := (le_max_right N _).trans big
  have size : 32 ≤ q := by omega
  have pred : q*r < D+3*r := evenOrder_predecessor D hr
  have scaled := Nat.mul_le_mul_right r size
  have large : 6*r < D := by nlinarith only [scaled,pred,hr]
  have double : 2*(r*Fintype.card V) ≤ 9*D := by
    have mul := Nat.mul_le_mul_right r nUpper
    nlinarith only [mul,pred,scaled,hr]
  have dense : (r:ℝ)*Fintype.card V ≤ (5-(1/2:ℝ))*D := by
    have read : (2:ℝ)*(r*Fintype.card V) ≤ 9*D := by exact_mod_cast double
    linarith
  exact Multigraph.endpointStructure_of_general hr large feasible cap
    (general hr ((le_max_left _ _).trans big) hd feasible cap bad dense) nUpper

theorem structure_of_edmonds (edmonds : EdmondsMatchingPolytopeTheorem)
    (eight : PlantholtEight) (nine : PlantholtTipnisNine) (ten : PlantholtTipnisTen) : StructureTheorem := by
  intro c cp c1
  obtain ⟨rN,rpos,regular⟩ := regular_structure_fin_of_edmonds edmonds ten c cp c1
  obtain ⟨gN,_,general⟩ := general_structure_of_edmonds edmonds eight nine ten c cp c1
  obtain ⟨eN,_,atEnd⟩ := endpoint_structure_of_edmonds edmonds eight nine ten
  let N := max (max rN gN) eN
  refine ⟨N,rpos.trans_le ((le_max_left _ _).trans (le_max_left _ _)),?_,4,endpointSharpness_four⟩
  intro n m D r hr G big hd feasible cap chromatic
  have bad : ¬ G.Colorable D := fun h => (Nat.not_le_of_lt chromatic) (G.chromaticIndex_le_of_colorable h)
  have size : Fintype.card (Fin n) = n := Fintype.card_fin n
  have regBig : rN ≤ n := ((le_max_left rN gN).trans (le_max_left _ eN)).trans big
  have genBig : gN ≤ Fintype.card (Fin n) := by
    rw [size]
    exact ((le_max_right rN gN).trans (le_max_left _ eN)).trans big
  have endBig : eN ≤ Fintype.card (Fin n) := by
    rw [size]
    exact (le_max_right (max rN gN) eN).trans big
  refine ⟨regular n m D r hr G regBig hd feasible cap chromatic,?_,?_⟩
  · intro dense
    exact general hr genBig hd feasible cap bad (by rwa [size])
  · intro orders
    exact atEnd hr endBig hd feasible cap bad (by rwa [size])

end Overfull.V64
