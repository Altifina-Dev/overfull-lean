import Overfull.V69PalettePermutationSampling
import Overfull.V69PaletteExpansionBounds
import Mathlib.Algebra.BigOperators.Field

/-! A bounded number of permutations expands small sets and joins every
two sets larger than a quarter of the ground set. -/

namespace Overfull.V69.Palette.Template
open Finset
open scoped Classical

variable {Ω A B : Type*} [Fintype Ω]

noncomputable def probability (S : Finset Ω) : ℝ := S.card / (Fintype.card Ω : ℝ)

private theorem prob_biUnion [DecidableEq Ω] (X : Finset A) (f : A → Finset Ω) :
    probability (X.biUnion f) ≤ ∑ x ∈ X, probability (f x) := by
  simp only [probability,←sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (card_biUnion_le (s := X) (t := f))) (Nat.cast_nonneg _)

private theorem grid_bound [DecidableEq Ω] (X : Finset A) (Y : Finset B) (f : A → B → Finset Ω) (q : ℝ)
    (bound : ∀ x ∈ X, ∀ y ∈ Y, probability (f x y) ≤ q) :
    probability (X.biUnion (fun x => Y.biUnion (f x))) ≤ X.card*Y.card*q := by
  apply (prob_biUnion ..).trans
  apply le_trans (sum_le_sum (fun x hx => (prob_biUnion ..).trans
    (sum_le_sum (fun y hy => bound x hx y hy)))) _
  simp [mul_assoc]

abbrev Draws (s : ℕ) := Fin 64 → Equiv.Perm (Fin s)

noncomputable def joint {s : ℕ} (X Y : Finset (Fin s)) : Finset (Draws s) :=
  Fintype.piFinset (fun _ => inside X Y)

def images {s : ℕ} (π : Draws s) (X : Finset (Fin s)) : Finset (Fin s) :=
  univ.biUnion (fun i => X.map (π i).toEmbedding)

theorem mem_joint {s : ℕ} {π : Draws s} {X Y : Finset (Fin s)} :
    π ∈ joint X Y ↔ images π X ⊆ Y := by
  simp [joint,inside,images,biUnion_subset_iff_forall_subset]

set_option maxHeartbeats 1500000 in
theorem expanding_matchings (s : ℕ) (hs : 0 < s) :
    ∃ π : Draws s,
      (∀ X : Finset (Fin s), 4*X.card ≤ s → 2*X.card ≤ (images π X).card) ∧
      ∀ X Y : Finset (Fin s), s < 4*X.card → s < 4*Y.card →
        ∃ i x, x ∈ X ∧ π i x ∈ Y := by
  let : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  let layer (j : ℕ) := (univ.powersetCard j).biUnion (fun X : Finset (Fin s) =>
    (univ.powersetCard (2*j)).biUnion (joint X))
  let smallBad := (range (s/4)).biUnion (fun j => layer (j+1))
  let large := univ.filter (fun X : Finset (Fin s) => s < 4*X.card)
  let bigBad := large.biUnion (fun X => large.biUnion (fun Y => joint X Yᶜ))
  have smallLayer (j : ℕ) (hj : 0 < j) (size : 4*j ≤ s) : probability (layer j) ≤ (1/8:ℝ)^j := by
    let q := (((2*j:ℕ):ℝ)/s)^(j*64)
    have one (X : Finset (Fin s)) (hx : X ∈ univ.powersetCard j)
        (Y : Finset (Fin s)) (hy : Y ∈ univ.powersetCard (2*j)) : probability (joint X Y) ≤ q := by
      simpa only [probability,joint,q,(mem_powersetCard.mp hx).2,(mem_powersetCard.mp hy).2,
        Fintype.card_fin] using repeated_draws X Y 64
    have grid := grid_bound (univ.powersetCard j) (univ.powersetCard (2*j)) joint q one
    simp only [card_powersetCard,card_univ,Fintype.card_fin] at grid
    exact grid.trans (small_sets_bound s j hj size)
  have lessSmall : probability smallBad ≤ 1/7 := by
    have H := (prob_biUnion (range (s/4)) (fun j => layer (j+1))).trans
      (sum_le_sum (fun j hj => smallLayer (j+1) (by omega) (by
        have := mem_range.mp hj
        omega)))
    have geometric (t : ℕ) : ∑ j ∈ range t, (1/8:ℝ)^j ≤ 8/7 := by
      induction t with
      | zero => norm_num
      | succ t ih =>
        rw [sum_range_succ']
        simp only [pow_succ,←sum_mul,pow_zero]
        linarith
    simp only [pow_succ,←sum_mul] at H
    change probability smallBad ≤ _ at H
    change probability smallBad ≤ _
    linarith only [H,geometric (s/4)]
  have largeSize : (large.card:ℝ) ≤ 2^s := by
    exact_mod_cast (show large.card ≤ 2^s by simpa using large.card_le_univ)
  have bigLayer (X : Finset (Fin s)) (hx : X ∈ large) (Y : Finset (Fin s)) (hy : Y ∈ large) :
      probability (joint X Yᶜ) ≤ (1/8:ℝ)^s / 4^s := by
    have H := repeated_draws X Yᶜ 64
    simp only [Fintype.card_fin,card_compl] at H
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left H (by positivity)).trans (large_sets_bound s _ _ hs
      (mem_filter.mp hx).2 (mem_filter.mp hy).2 (by simpa using Y.card_le_univ))
  have lessBig : probability bigBad ≤ (1/8:ℝ)^s := by
    apply (grid_bound _ _ _ _ bigLayer).trans
    have square := mul_le_mul largeSize largeSize (Nat.cast_nonneg _) (by positivity)
    have four : (2:ℝ)^s*2^s = 4^s := by rw [←mul_pow]; norm_num
    rw [four] at square
    calc
      _ ≤ (4:ℝ)^s*((1/8:ℝ)^s/4^s) := mul_le_mul_of_nonneg_right square (by positivity)
      _ = _ := by field_simp
  have smallSum : probability (smallBad ∪ bigBad) < 1 := by
    have hit : probability (smallBad ∪ bigBad) ≤ probability smallBad + probability bigBad := by
      simp only [probability,←add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le smallBad bigBad) (Nat.cast_nonneg _)
    have p := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num) (show 1 ≤ s by omega)
    rw [pow_one] at p
    linarith
  have np : (0:ℝ) < Fintype.card (Draws s) := by exact_mod_cast (Fintype.card_pos (α := Draws s))
  have pc := (div_lt_iff₀ np).mp smallSum
  rw [one_mul] at pc
  obtain ⟨π,_,good⟩ := exists_mem_notMem_of_card_lt_card
    (show (smallBad ∪ bigBad).card < (univ : Finset (Draws s)).card by exact_mod_cast pc)
  refine ⟨π,?_,?_⟩
  · intro X small
    by_contra! h
    obtain ⟨Y,sub,_,size⟩ := exists_subsuperset_card_eq (subset_univ (images π X)) h.le
      (by simp; omega : 2*X.card ≤ (univ : Finset (Fin s)).card)
    have xp : 0 < X.card := by omega
    let j := X.card - 1
    have succ : j+1 = X.card := by dsimp [j]; omega
    apply good (mem_union_left _ (mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),?_⟩))
    rw [succ]
    exact mem_biUnion.mpr ⟨X,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
      mem_biUnion.mpr ⟨Y,mem_powersetCard.mpr ⟨subset_univ _,size⟩,mem_joint.mpr sub⟩⟩
  · intro X Y bigX bigY
    by_contra! none
    apply good (mem_union_right _ (mem_biUnion.mpr ⟨X,mem_filter.mpr ⟨mem_univ _,bigX⟩,
      mem_biUnion.mpr ⟨Y,mem_filter.mpr ⟨mem_univ _,bigY⟩,mem_joint.mpr ?_⟩⟩))
    intro z hz
    obtain ⟨i,_,hz⟩ := mem_biUnion.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    exact mem_compl.mpr (none i x hx)

end Overfull.V69.Palette.Template
