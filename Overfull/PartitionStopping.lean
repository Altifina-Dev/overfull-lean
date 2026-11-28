import Overfull.PartitionRank
import Overfull.PartitionCuts

/-! Termination of the symmetric cut refinement in Lemma 2.1. The
thresholds are fixed before the input graph. The output includes the stage,
so the subsequent walk length can be selected from the same finite list. -/

namespace Overfull.Partition
open Overfull.Refinement Overfull.Expansion

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
theorem exists_stopping_partition (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V ≃ V) (inv : Function.Involutive σ)
    (automorphism : ∀ x y, G.Adj x y ↔ G.Adj (σ x) (σ y))
    (d : ℕ) (m : ℝ) (hm : 0 < m) (order : (Fintype.card V : ℝ) ≤ 2*m)
    (degrees : ∀ v, G.degree v ≤ d) (lower : m/6 ≤ (d : ℝ)) (t : ℕ → ℝ)
    (positive : ∀ j, 0 < t j) (mono : Monotone t) (tiny : ∀ j ≤ 20, t j ≤ 1/1000000)
    (initial : (deficiency G (fun _ : V => ()) d : ℝ) ≤ t 0 * m^2) :
    ∃ j < 20, ∃ (I : Type) (eqI : DecidableEq I) (c : V → I), letI := eqI; Stable c σ ∧
      (deficiency G c d : ℝ) ≤ 81 * t j * m^2 ∧
      ∀ i, balanced G (fiber c i) m (t (j+1) * m^2) := by
  classical
  let B (j : ℕ) := (1 + 4*(j : ℝ)) * t j * m^2
  have cap (j : ℕ) (maxj : j ≤ 20) : B j ≤ 81 * t j * m^2 := by
    have h : (j : ℝ) ≤ 20 := by exact_mod_cast maxj
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : 1+4*(j:ℝ) ≤ 81) (positive j).le)
      (sq_nonneg m)
  suffices reach : ∀ fuel j : ℕ, j + fuel = 20 → ∀ (I : Type) [DecidableEq I] (c : V → I),
      Stable c σ → (deficiency G c d : ℝ) ≤ B j → j ≤ (large c m).card →
      ∃ k < 20, ∃ (K : Type) (eqK : DecidableEq K) (p : V → K), letI := eqK; Stable p σ ∧
        (deficiency G p d : ℝ) ≤ 81 * t k * m^2 ∧
        ∀ i, balanced G (fiber p i) m (t (k+1) * m^2) by
    exact reach 20 0 rfl Unit (fun _ => ()) (fun _ _ => Iff.rfl)
      (by simpa [B] using initial) (Nat.zero_le _)
  intro fuel
  induction fuel with
  | zero =>
    intro j atEnd I eqI c _ _ rank
    have bound := rank_lt_twenty c hm order
    omega
  | succ fuel ih =>
    intro j stage I eqI c stable lossBound rank
    by_cases done : ∀ i, balanced G (fiber c i) m (t (j+1)*m^2)
    · exact ⟨j, by omega, I, eqI, c, stable, lossBound.trans (cap j (by omega)), done⟩
    push Not at done
    obtain ⟨i, noCutBound⟩ := done
    unfold balanced at noCutBound
    push Not at noCutBound
    obtain ⟨S, sub, left, right, sparse⟩ := noCutBound
    let c' := refine c σ S
    have pairs := split_budget G c i S (fun x hx => (Finset.mem_filter.mp (sub hx)).2)
    have growth := deficiency_refine_le G c σ S stable automorphism degrees
    have growth' : (deficiency G c' d : ℝ) ≤
        (deficiency G c d : ℝ) + 2 * ((splitEdges G c (bit S)).card : ℝ) := by exact_mod_cast growth
    change ((splitEdges G c (bit S)).card : ℝ) ≤ 2 * between G S (fiber c i \ S) at pairs
    have magnify := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mono (Nat.le_succ j)) (by positivity : 0 ≤ 1+4*(j:ℝ))) (sq_nonneg m)
    have next : (deficiency G c' d : ℝ) ≤ B (j+1) := by
      dsimp [B] at lossBound ⊢
      push_cast
      linarith only [growth', lossBound, pairs, sparse, magnify]
    have small := small_count G c' hm lower (next.trans (cap _ (by omega)))
    have sm : ((smallVertices c' m).card : ℝ) < m/40 := by
      apply small.trans_lt
      have h := mul_le_mul_of_nonneg_right (tiny (j+1) (by omega)) hm.le
      linarith
    have inc := rank_increases c σ S i sub left right sm
    exact ih (j+1) (by omega) _ c' (refine_stable stable inv S) next (rank.trans_lt inc)

end Overfull.Partition
