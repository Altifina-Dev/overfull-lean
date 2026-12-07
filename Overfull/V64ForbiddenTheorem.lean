import Overfull.V64ForbiddenFamilies

/-! Theorem 12.4, including the two sharp examples for each positive m
and their stated asymptotic and exact ratios. -/

namespace Overfull.V64

open Finset ForbiddenExamples Filter
open scoped Classical Topology

/-- Both sharpness families of **Theorem 12.4**. -/
theorem forbidden_sharpness {W : Type} [Fintype W] (F : SimpleGraph W) {t : ℕ}
    (t6 : 6 ≤ t) (chrom : F.chromaticNumber = t) :
    (∀ m : ℕ, 0 < m →
      (∃ T : SharpExpansion.FiniteGraph, Example T (8*(t-1)*m+1) (2*(t-2)*m) (t-1) ∧ F.Free T.graph.bundleSupport) ∧
      (7 ≤ t → ∃ T : SharpExpansion.FiniteGraph, Example T (10*(t-1)*m) (2*(t-2)*m) (t-1) ∧
        F.Free T.graph.bundleSupport ∧ T.graph.Regular (2*(t-2)*m) ∧ ¬ T.graph.OneFactorization (2*(t-2)*m) ∧
        ((2*(t-2)*m : ℕ):ℝ)/T.graph.order = ((t:ℝ)-2)/(5*(t-1)))) ∧
    Tendsto (fun m : ℕ => ((2*(t-2)*m : ℕ):ℝ)/(8*(t-1)*m+1 : ℕ)) atTop (𝓝 (((t:ℝ)-2)/(4*(t-1)))) := by
  let k := t-2
  have p : k+1 = t-1 := by dsimp [k]; omega
  have kt : (k:ℝ) = (t:ℝ)-2 := by dsimp [k]; exact_mod_cast Nat.cast_sub (by omega : 2 ≤ t)
  have pt : ((t-1:ℕ):ℝ) = (t:ℝ)-1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ t)
  have tpos : (1:ℝ) < t := by exact_mod_cast (show 1 < t by omega)
  have no : ¬ F.Colorable (t-1) := by
    intro col
    have le := col.chromaticNumber_le
    rw [chrom] at le
    exact (show ¬ t ≤ t-1 by omega) (by exact_mod_cast le)
  constructor
  · intro m pos
    obtain ⟨⟨U,irreg⟩,T,reg,regular⟩ := both_families k m (by dsimp [k]; omega) pos
    rw [p] at irreg reg
    refine ⟨⟨U,irreg,SimpleGraph.free_of_colorable no irreg.color⟩,fun _ =>
      ⟨T,reg,SimpleGraph.free_of_colorable no reg.color,regular,fun fac => reg.bad ⟨fac.choose,fac.choose_spec.1⟩,?_⟩⟩
    rw [reg.order_eq]
    change ((2*k*m:ℕ):ℝ)/(10*(t-1)*m : ℕ) = _
    push_cast
    rw [kt,pt]
    field_simp [show (m:ℝ) ≠ 0 by exact_mod_cast pos.ne',show (t:ℝ)-1 ≠ 0 by linarith]
    ring
  · have limit := tendsto_add_mul_div_add_mul_atTop_nhds (0:ℝ) 1 (2*(t-2 : ℝ))
      (d := 8*((t:ℝ)-1)) (by positivity)
    have ratio : (2*((t:ℝ)-2))/(8*(t-1)) = ((t:ℝ)-2)/(4*(t-1)) := by
      field_simp [show (t:ℝ)-1 ≠ 0 by linarith]
      ring
    rw [ratio] at limit
    apply limit.congr
    intro m
    push_cast
    simp only [zero_add]
    change _ = (2*(k:ℝ)*m)/(8*((t-1:ℕ):ℝ)*m+1)
    rw [kt,pt,add_comm]

/-- The order threshold for both parts and the examples attaining their
leading constants, with precisely the cited inputs for the coloring criterion. -/
theorem forbidden_subgraphs (erdos : ErdosStoneSimonovitsTheorem) (edmonds : EdmondsMatchingPolytopeTheorem)
    (ten : PlantholtTipnisTen) {W : Type} [Fintype W] (F : SimpleGraph W) {t : ℕ} (t6 : 6 ≤ t)
    (chrom : F.chromaticNumber = t) {ε : ℝ} (eps : 0 < ε) :
    (∃ n₀ : ℕ, 0 < n₀ ∧ ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (r : ℕ),
      0 < r → n₀ ≤ G.order → G.MultiplicityLE r → F.Free G.bundleSupport →
      (((((t:ℝ)-2)/(4*(t-1))+ε)*r*G.order ≤ G.maxDegree) → (G.chromaticIndex = G.maxDegree ↔ G.NoOverfull G.maxDegree)) ∧
      (7 ≤ t → G.Regular G.maxDegree → ((((t:ℝ)-2)/(5*(t-1))+ε)*r*G.order ≤ G.maxDegree) →
        (G.OneFactorization G.maxDegree ↔ G.NoOverfull G.maxDegree))) ∧
    (∀ m : ℕ, 0 < m →
      (∃ T : SharpExpansion.FiniteGraph, Example T (8*(t-1)*m+1) (2*(t-2)*m) (t-1) ∧ F.Free T.graph.bundleSupport) ∧
      (7 ≤ t → ∃ T : SharpExpansion.FiniteGraph, Example T (10*(t-1)*m) (2*(t-2)*m) (t-1) ∧
        F.Free T.graph.bundleSupport ∧ T.graph.Regular (2*(t-2)*m) ∧ ¬ T.graph.OneFactorization (2*(t-2)*m) ∧
        ((2*(t-2)*m : ℕ):ℝ)/T.graph.order = ((t:ℝ)-2)/(5*(t-1)))) ∧
    Tendsto (fun m : ℕ => ((2*(t-2)*m : ℕ):ℝ)/(8*(t-1)*m+1 : ℕ)) atTop (𝓝 (((t:ℝ)-2)/(4*(t-1)))) :=
  ⟨forbidden_coloring_criteria erdos edmonds ten F t6 chrom eps,forbidden_sharpness F t6 chrom⟩

/-- The two complete-graph specializations following Theorem 12.4. The
common order threshold depends only on c. -/
theorem forbidden_cliques (erdos : ErdosStoneSimonovitsTheorem) (edmonds : EdmondsMatchingPolytopeTheorem)
    (ten : PlantholtTipnisTen) {c : ℝ} (hc : 0 < c) (small : c < 1) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (r : ℕ),
      0 < r → n₀ ≤ G.order → G.MultiplicityLE r → G.Feasible G.maxDegree →
      (((⊤ : SimpleGraph (Fin 6)).Free G.bundleSupport) → (r:ℝ)*G.order/(5-c) ≤ G.maxDegree →
        G.Colorable G.maxDegree) ∧
      (((⊤ : SimpleGraph (Fin 7)).Free G.bundleSupport) → (r:ℝ)*G.order/(6-c) ≤ G.maxDegree →
        G.Regular G.maxDegree → G.OneFactorization G.maxDegree) := by
  have chrom (j : ℕ) : (⊤ : SimpleGraph (Fin j)).chromaticNumber = j := by simp [SimpleGraph.chromaticNumber_top]
  obtain ⟨N,pN,H⟩ := forbidden_coloring_criteria erdos edmonds ten _ (by decide : 6 ≤ 6) (chrom 6)
    (sub_pos.mpr (one_div_lt_one_div_of_lt (by linarith : 0 < 5-c) (by linarith : 5-c < 5)))
  obtain ⟨M,_,K⟩ := forbidden_coloring_criteria erdos edmonds ten _ (by decide : 6 ≤ 7) (chrom 7)
    (sub_pos.mpr (one_div_lt_one_div_of_lt (by linarith : 0 < 6-c) (by linarith : 6-c < 6)))
  refine ⟨max N M,by omega,?_⟩
  intro V E _ _ G r rp big cap feasible
  constructor
  · intro free dense
    apply (G.chromaticIndex_eq_maxDegree_iff).mp
    apply ((H V E G r rp (by omega) cap free).1 ?_).mpr feasible.2
    convert dense using 1
    norm_num
    ring
  · intro free dense reg
    apply ((K V E G r rp (by omega) cap free).2 (by decide) reg ?_).mpr feasible.2
    convert dense using 1
    norm_num
    ring

end Overfull.V64
