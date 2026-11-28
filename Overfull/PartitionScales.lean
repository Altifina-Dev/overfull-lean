import Overfull.CoverPartition
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! The finite, graph-independent scale choices in the sparse-partition lemma. -/

namespace Overfull.Partition

open Overfull.Refinement Overfull.DoubleCover

private theorem exists_length (t : ℝ) : ∃ L : ℕ, 3 ≤ L ∧ Odd L ∧ 4/t + 5 ≤ (L : ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (4/t + 5)
  refine ⟨2*k+3, by omega, ⟨k+1, by omega⟩, ?_⟩
  push_cast
  linarith [Nat.cast_nonneg k (α := ℝ)]

open scoped Classical in
noncomputable def scaleLength (t : ℝ) : ℕ := Nat.find (exists_length t)

open scoped Classical in
theorem scaleLength_spec (t : ℝ) :
    3 ≤ scaleLength t ∧ Odd (scaleLength t) ∧ 4/t+5 ≤ (scaleLength t : ℝ) :=
  Nat.find_spec (exists_length t)

noncomputable def scaleCoefficient (t : ℝ) : ℝ := (t/16)^(scaleLength t - 1)

theorem scaleCoefficient_mem {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    0 < scaleCoefficient t ∧ scaleCoefficient t ≤ 1 :=
  ⟨pow_pos (by positivity) _, pow_le_one₀ (by positivity) (by linarith)⟩

/-- The dimensionless degree loss is `a j`. Its square identifies it with
the manuscript's `18 * sqrt (t j)` at each of the twenty transitions. -/
theorem twenty_scales (ε : ℝ → ℕ → ℝ)
    (pos : ∀ b L, 0 < b → b ≤ 1 → 3 ≤ L → Odd L → 0 < ε b L) :
    ∃ t a : ℕ → ℝ, (∀ j, 0 < t j ∧ t j < 1/1000000) ∧ Monotone t ∧
      ∀ j < 20, t j < t (j+1) ∧ 0 < a j ∧ 324*t j = (a j)^2 ∧
        8*a j < t (j+1) ∧ a j < ε (scaleCoefficient (t (j+1))) (scaleLength (t (j+1))) ∧
        a j < 1/100 := by
  let q (x : ℝ) := min (x/8) (min (ε (scaleCoefficient x) (scaleLength x)) (1/100))
  have facts (x : ℝ) (hx : 0 < x) (h₁ : x ≤ 1) :
      0 < q x ∧ q x ≤ x/8 ∧ q x ≤ ε (scaleCoefficient x) (scaleLength x) ∧ q x ≤ 1/100 := by
    have b := scaleCoefficient_mem hx h₁
    have l := scaleLength_spec x
    have e := pos _ _ b.1 b.2 l.1 l.2.1
    exact ⟨lt_min (by positivity) (lt_min e (by norm_num)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  let f (x : ℝ) := (q x/36)^2
  have falls (x : ℝ) (hx : 0 < x) (h₁ : x ≤ 1) : 0 < f x ∧ f x < x := by
    obtain ⟨hq,hqx,_,hq₁⟩ := facts x hx h₁
    dsimp [f]
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right hq₁ hq.le]
  let rev : ℕ → ℝ := Nat.rec (1/2000000) (fun _ x => f x)
  have valid (n : ℕ) : 0 < rev n ∧ rev n < 1/1000000 := by
    induction n with
    | zero => norm_num [rev]
    | succ n ih =>
      have dec := falls _ ih.1 (by linarith [ih.2])
      exact ⟨dec.1, dec.2.trans ih.2⟩
  have dec (n : ℕ) : rev (n+1) < rev n :=
    (falls _ (valid n).1 (by linarith [(valid n).2])).2
  have anti : Antitone rev := antitone_nat_of_succ_le (fun n => (dec n).le)
  let t (j : ℕ) := rev (20-j)
  let a (j : ℕ) := q (t (j+1))/2
  refine ⟨t,a,fun j => valid _,fun i j h => anti (Nat.sub_le_sub_left h 20),?_⟩
  intro j hj
  have revIndex : 20-j = (20-(j+1))+1 := by omega
  have prev : t j = f (t (j+1)) := by unfold t; rw [revIndex]
  have opt := facts _ (valid (20-(j+1))).1 (by linarith [(valid (20-(j+1))).2])
  change 0 < q (t (j+1)) ∧ q (t (j+1)) ≤ t (j+1)/8 ∧
    q (t (j+1)) ≤ ε (scaleCoefficient (t (j+1))) (scaleLength (t (j+1))) ∧
    q (t (j+1)) ≤ 1/100 at opt
  obtain ⟨h₀,h₁,h₂,h₃⟩ := opt
  dsimp [a]
  refine ⟨?_, by positivity, ?_, by linarith, by linarith, by linarith⟩
  · unfold t
    rw [revIndex]
    exact dec _
  · rw [prev]
    dsimp [f]
    ring

universe u

open scoped Classical in
/-- One positive deficiency constant and twenty candidate parameter pairs
work for every graph of order at least 100 in the order-degree range. -/
theorem cover_with_prescribed_tolerance (ε : ℝ → ℕ → ℝ)
    (pos : ∀ b L, 0 < b → b ≤ 1 → 3 ≤ L → Odd L → 0 < ε b L) :
    ∃ ζ > (0 : ℝ), ∃ T : Fin 20 → ℝ,
      (∀ i, 0 < T i ∧ T i < 1/1000000 ∧ 0 < scaleCoefficient (T i) ∧
        scaleCoefficient (T i) ≤ 1 ∧ 3 ≤ scaleLength (T i) ∧ Odd (scaleLength (T i)) ∧
        4/(T i)+5 ≤ (scaleLength (T i) : ℝ)) ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        let m : ℝ := Fintype.card V
        let d := G.maxDegree
        100 ≤ m → m ≤ 5*d+8 → (∑ v, (d-G.degree v) : ℕ) ≤ ζ*m^2 →
        ∃ (i : Fin 20) (h : ℝ) (I : Type) (eqI : DecidableEq I) (c : V × Bool → I)
          (D : Finset (V × Bool)), letI := eqI
          0 < h ∧ h < ε (scaleCoefficient (T i)) (scaleLength (T i))*m ∧
          8*h < T i*m ∧ m/6 < d-h ∧ Stable c sheetFlip ∧ (D.card : ℝ) ≤ h/2 ∧
          (∀ v, sheetFlip v ∈ D ↔ v ∈ D) ∧
          (∀ v ∉ D, d-h ≤ (Expansion.into (cover G) (fiber c (c v) \ D) v : ℝ)) ∧
          ∀ l, balanced (cover G) (fiber c l \ D) m (T i*m^2/2) := by
  classical
  obtain ⟨t,a,valid,mono,step⟩ := twenty_scales ε pos
  refine ⟨t 0/2,by linarith [(valid 0).1],fun i => t (i.val+1),?_,?_⟩
  · intro i
    have v := valid (i.val+1)
    have b := scaleCoefficient_mem v.1 (by linarith [v.2])
    exact ⟨v.1, v.2, b.1, b.2, scaleLength_spec _⟩
  intro V _ _ G _ m d order range budget
  have hm : 0 < m := by linarith
  have lower : m/6 ≤ (d : ℝ) := by linarith
  have upper : d ≤ Fintype.card V := G.maxDegree_le_of_forall_degree_le _
    (fun v => (G.degree_lt_card_verts v).le)
  let r (j : ℕ) := a j*m/2
  have rpos (j : ℕ) (hj : j < 20) : 0 < r j := by
    dsimp [r]
    exact div_pos (mul_pos (step j hj).2.1 hm) (by norm_num)
  have rsq (j : ℕ) (hj : j < 20) : 81*t j*m^2 ≤ (r j)^2 := by
    dsimp [r]
    nlinarith only [congrArg (fun x : ℝ => x*m^2) (step j hj).2.2.1]
  have rscale (j : ℕ) (hj : j < 20) : 2*r j ≤ t (j+1)*m := by
    dsimp [r]
    have ha : a j < t (j+1) := by linarith [(step j hj).2.2.2.1, (step j hj).2.1]
    linarith only [mul_lt_mul_of_pos_right ha hm]
  obtain ⟨j,hj,I,eqI,c,D,stable,del,flip,deg,cuts⟩ := partition_cover_before_projection
    G d m hm rfl lower (by dsimp [m]; exact_mod_cast upper) le_rfl t r (fun j => (valid j).1) mono
      (fun j _ => (valid j).2.le) rpos rsq rscale (by linarith)
  let _ : DecidableEq I := eqI
  obtain ⟨_,apos,_,cut,eps,small⟩ := step j hj
  refine ⟨⟨j,hj⟩,a j*m,I,eqI,c,D,mul_pos apos hm,mul_lt_mul_of_pos_right eps hm,?_,?_,
    stable,del,flip,?_,cuts⟩
  · change 8*(a j*m) < t (j+1)*m
    linarith only [mul_lt_mul_of_pos_right cut hm]
  · linarith [mul_lt_mul_of_pos_right small hm]
  · intro v hv
    apply le_trans _ (deg v hv)
    dsimp [r]
    linarith

end Overfull.Partition
