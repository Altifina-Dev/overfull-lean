import Overfull.PartitionPruning

/-! Strict increase in the number of large cells under a symmetric balanced split. -/

namespace Overfull.Partition

open Overfull.Refinement

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

noncomputable def large (c : V → I) (m : ℝ) : Finset I :=
  (Finset.univ.image c).filter fun i => m/10 < ((fiber c i).card : ℝ)

omit [DecidableEq V] in
private theorem large_of_not_small (c : V → I) {x : V} {m : ℝ} (h : x ∉ smallVertices c m) :
    c x ∈ large c m := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem c (Finset.mem_univ x), ?_⟩
  exact lt_of_not_ge fun ht => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)

omit [DecidableEq V] in
private theorem represented (c : V → I) {m : ℝ}
    (small : ((smallVertices c m).card : ℝ) < m/40) (A : Finset V)
    (size : m/40 ≤ (A.card : ℝ)) : ∃ x ∈ A, c x ∈ large c m := by
  by_contra! h
  have sub : A ⊆ smallVertices c m := by
    intro x hx
    by_contra hv
    exact h x hx (large_of_not_small c hv)
  have con : (A.card : ℝ) ≤ (smallVertices c m).card := by exact_mod_cast Finset.card_le_card sub
  linarith

theorem rank_increases (c : V → I) (σ : V → V) (S : Finset V) (i : I)
    {m : ℝ} (sub : S ⊆ fiber c i)
    (left : m/40 ≤ (S.card : ℝ)) (right : m/40 ≤ ((fiber c i \ S).card : ℝ))
    (small : ((smallVertices (refine c σ S) m).card : ℝ) < m/40) :
    (large c m).card < (large (refine c σ S) m).card := by
  let c' := refine c σ S
  let A := large c' m
  have projects : large c m ⊆ A.image Prod.fst := by
    intro l hl
    have hsize := (Finset.mem_filter.mp hl).2
    obtain ⟨x, hxl, hx⟩ := represented c' small (fiber c l) (by linarith)
    exact Finset.mem_image.mpr ⟨c' x, hx, (Finset.mem_filter.mp hxl).2⟩
  obtain ⟨x,hx,hxl⟩ := represented c' small S left
  obtain ⟨y,hy,hyl⟩ := represented c' small (fiber c i \ S) right
  have hxi : c x = i := (Finset.mem_filter.mp (sub hx)).2
  have hyi : c y = i := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
  have hn : y ∉ S := (Finset.mem_sdiff.mp hy).2
  have different : c' x ≠ c' y := by
    intro heq
    have bits : bit S x = bit S y := congrArg (fun p : I × Bool × Bool => p.2.1) heq
    simp [bit, hx, hn] at bits
  have notInj : ¬Set.InjOn Prod.fst (↑A : Set (I × Bool × Bool)) := by
    intro hi
    exact different (hi hxl hyl (hxi.trans hyi.symm))
  have hne : (A.image Prod.fst).card ≠ A.card := fun eq => notInj (Finset.injOn_of_card_image_eq eq)
  exact (Finset.card_le_card projects).trans_lt (lt_of_le_of_ne Finset.card_image_le hne)

theorem rank_lt_twenty (c : V → I) {m : ℝ} (hm : 0 < m) (order : (Fintype.card V : ℝ) ≤ 2*m) :
    (large c m).card < 20 := by
  let A := large c m
  have disjoint : (↑A : Set I).PairwiseDisjoint (fiber c) := by
    intro i _ j _ hn
    apply Finset.disjoint_left.mpr
    intro v hi hj
    exact hn ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  have cap : (∑ i ∈ A, (fiber c i).card) ≤ Fintype.card V := by
    rw [← Finset.card_biUnion disjoint]
    exact Finset.card_le_univ _
  have cap' : (∑ i ∈ A, ((fiber c i).card : ℝ)) ≤ Fintype.card V := by exact_mod_cast cap
  change A.card < 20
  by_contra! hh
  have hn : A.Nonempty := Finset.card_pos.mp (by omega)
  have pos := Finset.sum_lt_sum_of_nonempty hn (fun i hi =>
    (show m/10 < ((fiber c i).card : ℝ) from (Finset.mem_filter.mp hi).2))
  simp only [Finset.sum_const, nsmul_eq_mul] at pos
  have hh' : (20 : ℝ) ≤ A.card := by exact_mod_cast hh
  nlinarith [mul_le_mul_of_nonneg_right hh' hm.le]

end Overfull.Partition
