import Overfull.V64GeneralClassResistance
import Overfull.V64GeneralClassCubicRemainder
import Overfull.V64GeneralClassOddRemainder
import Overfull.V64SharpRegularFamily

/-! Regular resistance in Corollary 11.5 and all of Proposition 11.6(2),
including the simple regular examples at order 5Δ+5. -/

namespace Overfull.V64

open Finset SharpExpansion
open scoped Classical

theorem regular_resistance_of_edmonds (edmonds : EdmondsMatchingPolytopeTheorem) (ten : PlantholtTipnisTen)
    {c : ℝ} (cp : 0 < c) (c1 : c < 1) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ {D r : ℕ} (_hr : 0 < r) {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E},
      n₀ ≤ G.order → 0 < D → G.Feasible D → G.MultiplicityLE r → G.Regular D →
      (r:ℝ)*G.order ≤ (6-c)*D → ¬ G.OneFactorization D → G.HasResistance D 2 := by
  obtain ⟨N,pos,packing⟩ := regular_petersen_packing_of_edmonds edmonds ten cp c1
  refine ⟨N,pos,?_⟩
  intro D r hr V E _ _ G big hd feasible cap reg dense bad
  obtain ⟨p⟩ := packing hr big hd feasible cap reg dense bad
  exact ⟨p.colorable_erase_two,Multigraph.regular_resistance_ge_two reg
    (G.even_order_of_regular_noOverfull hd reg feasible.2)
    (fun col => bad ((G.colorable_iff_oneFactorization_of_regular reg).mp col))⟩

theorem resistance_two_examples_of_edmonds (edmonds : EdmondsMatchingPolytopeTheorem) (ten : PlantholtTipnisTen)
    (γ : ℝ) (g5 : 5 < γ) : ∃ L : ℕ, ∀ {D : ℕ}, L ≤ D → Odd D →
    ∃ T : FiniteGraph, T.graph.order = 5*D+5 ∧ T.graph.Regular D ∧ T.graph.Feasible D ∧
      T.graph.MultiplicityLE 1 ∧ T.graph.maxDegree = D ∧ (T.graph.order:ℝ) ≤ γ*D ∧ T.graph.HasResistance D 2 := by
  obtain ⟨N,_,reg⟩ := regular_resistance_of_edmonds edmonds ten (c := 1/2) (by norm_num) (by norm_num)
  obtain ⟨k,hk⟩ := exists_nat_gt (5/(γ-5))
  refine ⟨max (max N 10) k,?_⟩
  intro D big odd
  let n := 5*D+5
  have large := ((le_max_right N 10).trans (le_max_left _ _)).trans big
  have nBig : N ≤ n := ((le_max_left N 10).trans (le_max_left _ _)).trans (big.trans (by dsimp [n]; omega))
  obtain ⟨u,hu⟩ := odd
  have positive : 0 < (1:ℕ) := by decide
  have small : evenOrder D 1 positive ≤ D+1 :=
    (evenOrder_isLeast D positive).2 ⟨by omega,⟨u+1,by omega⟩,by simp⟩
  obtain ⟨T,order,_,regular,feasible,maximum,cap,chi,_⟩ := SharpExpansion.regular_even (D := D) (n := n)
    (by omega) positive ⟨5*(u+1),by dsimp [n]; omega⟩ (by dsimp [n]; omega)
  have no : ¬T.graph.OneFactorization D := by
    rintro ⟨f,proper,_⟩
    have read := T.graph.chromaticIndex_le_of_colorable (show T.graph.Colorable D from ⟨f,proper⟩)
    omega
  have dreal : (10:ℝ) ≤ D := by exact_mod_cast large
  have kn : (k:ℝ) ≤ D := by exact_mod_cast (le_max_right (max N 10) k).trans big
  have g : (5:ℝ) ≤ (γ-5)*D := by
    have product := mul_le_mul_of_nonneg_right kn (by linarith : 0 ≤ γ-5)
    have step := (div_lt_iff₀ (by linarith : 0 < γ-5)).mp hk
    linarith
  have count : (T.graph.order:ℝ) = 5*D+5 := by exact_mod_cast order
  refine ⟨T,order,regular,feasible,cap,maximum,by linarith,?_⟩
  exact reg positive (order ▸ nBig) (by omega) feasible cap regular (by rw [count]; linarith) no

theorem general_resistance_partition_of_edmonds (edmonds : EdmondsMatchingPolytopeTheorem)
    (eight : PlantholtEight) (nine : PlantholtTipnisNine) (ten : PlantholtTipnisTen)
    {c : ℝ} (cp : 0 < c) (c1 : c < 1) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ {D r : ℕ} (_hr : 0 < r) {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E},
      n₀ ≤ G.order → 0 < D → G.Feasible D → G.MultiplicityLE r → (r:ℝ)*G.order ≤ (5-c)*D → ¬ G.Colorable D →
      G.HasResistance D 1 ∧
      (∃ (F : Finset E) (M : Fin (D-2) → Finset E), G.OneOddCycleMaxTwo F ∧ G.PartitionsComplement F M) ∧
      ∃ (R : Finset E) (M : Fin (D-3) → Finset E), G.PartitionsComplement R M ∧ (G.onEdges R).Feasible 3 ∧
        (G.onEdges R).chromaticIndex = 4 ∧ (G.onEdges R).MatchingCover 2 6 := by
  obtain ⟨N,pos,general⟩ := general_structure_of_edmonds edmonds eight nine ten c cp c1
  obtain ⟨B,_,cubic⟩ := general_cubic_remainder_of_edmonds edmonds ten cp c1
  refine ⟨max N B,pos.trans_le (le_max_left _ _),?_⟩
  intro D r hr V E _ _ G big hd feasible cap dense bad
  have cls := general hr ((le_max_left _ _).trans big) hd feasible cap bad dense
  obtain ⟨e,col⟩ := Multigraph.exists_colorable_edge_deletion hd cls
  refine ⟨⟨?_,?_⟩,Multigraph.odd_remainder_of_colorable_deletion feasible.1 bad e col,
    cubic hr ((le_max_right _ _).trans big) hd feasible cap dense bad⟩
  · have eq : ({e} : Finset E)ᶜ = univ.erase e := by ext f; simp
    exact ⟨{e},card_singleton _,eq ▸ col⟩
  · intro B h
    by_contra! less
    have eq := card_eq_zero.mp (show B.card = 0 by omega)
    obtain ⟨c,proper⟩ := h
    let j (e : E) : ↥(Bᶜ : Finset E) := ⟨e,by simp [eq]⟩
    exact bad ⟨fun e => c (j e),fun {v e f} he hf same =>
      congrArg Subtype.val (@proper v (j e) (j f) he hf same)⟩

end Overfull.V64
