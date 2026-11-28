import Overfull.PackingChoice

/-! The terminal step of the weighted packing argument. It returns a family of
actual edge-disjoint triangles and gives a bound at every vertex, including
colour vertices when the argument is used in the augmented graph. -/

namespace Overfull.TriangleRemoval
open Finset Overfull.PackingError

variable {E V : Type*} [DecidableEq E]

/-- Record the triangles deleted on a prefix of the removal process. -/
theorem deleted_family (F : Finset (Finset E)) (S : ℕ → Finset E) (r : ℕ → Finset E)
    (T : ℕ) (legal : ∀ j < T, r j ∈ F ∧ r j ⊆ S j ∧ S (j+1) = S j \ r j) :
    ∃ P ⊆ F, (P : Set (Finset E)).PairwiseDisjoint id ∧
      P.biUnion id = S 0 \ S T ∧ S T ⊆ S 0 := by
  classical
  induction T with
  | zero => exact ⟨∅, empty_subset _, by simp, by simp, Subset.rfl⟩
  | succ j ih =>
    obtain ⟨P,sub,dis,union,inside⟩ := ih (fun i hi => legal i (by omega))
    obtain ⟨member,avail,step⟩ := legal j (by omega)
    refine ⟨insert (r j) P, insert_subset member sub, ?_, ?_, ?_⟩
    · intro a ha b hb ne
      have separate (t : Finset E) (ht : t ∈ P) : Disjoint (r j) t := by
        apply disjoint_left.mpr
        intro e he hte
        have hu : e ∈ P.biUnion id := mem_biUnion.mpr ⟨t,ht,hte⟩
        rw [union] at hu
        exact (mem_sdiff.mp hu).2 (avail he)
      rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
      · exact (ne rfl).elim
      · exact separate b hb
      · exact (separate a ha).symm
      · exact dis ha hb ne
    · rw [biUnion_insert,union,step]
      ext e
      have h₁ := @avail e
      have h₂ := @inside e
      simp only [id_eq,mem_union,mem_sdiff]
      tauto
    · rw [step]
      exact sdiff_subset.trans inside

noncomputable def lastRound (N m κ : ℝ) : ℕ := ⌊N*(1-m^(-κ))/3⌋₊

theorem lastRound_survival {N m κ : ℝ} (hN : 0 < N) (hm : 1 ≤ m) (hk : 0 ≤ κ) :
    m^(-κ) ≤ survival N (lastRound N m κ) ∧
    survival N (lastRound N m κ) ≤ m^(-κ)+3/N := by
  have powle := Real.rpow_le_one_of_one_le_of_nonpos hm (neg_nonpos.mpr hk)
  have h := Nat.floor_le (div_nonneg (mul_nonneg hN.le (sub_nonneg.mpr powle)) (by norm_num : (0:ℝ) ≤ 3))
  have q := Nat.lt_floor_add_one (N*(1-m^(-κ))/3)
  change (lastRound N m κ : ℝ) ≤ _ at h
  change _ < (lastRound N m κ : ℝ)+1 at q
  unfold survival
  constructor
  · apply le_sub_iff_add_le.mpr
    rw [← le_sub_iff_add_le', div_le_iff₀ hN]
    linarith
  · have cmp : (1-m^(-κ))*N ≤ 3*(lastRound N m κ : ℝ)+3 := by linarith
    field_simp
    linarith

/-- Once the tracking inequality holds at the last round, the maximum
remaining degree has the advertised exponent. -/
theorem terminal_packing (F : Finset (Finset E)) (stars : V → Finset E)
    (S : ℕ → Finset E) (r : ℕ → Finset E) {N m μ κ : ℝ}
    (hN : 0 < N) (hm : 1 ≤ m) (hμ : 0 < μ) (hk : 0 ≤ κ) (mesh : 3/N ≤ m^(-κ))
    (initial : ∀ v, ((stars v ∩ S 0).card : ℝ) ≤ μ*m)
    (legal : ∀ j < lastRound N m κ, r j ∈ F ∧ r j ⊆ S j ∧ S (j+1) = S j \ r j)
    (tracked : ∀ v, let s := survival N (lastRound N m κ)
      |s*((stars v ∩ S (lastRound N m κ)).card/(μ*m)) - s^2*((stars v ∩ S 0).card/(μ*m))| ≤ s^2/2) :
    ∃ P ⊆ F, (P : Set (Finset E)).PairwiseDisjoint id ∧
      ∀ v, ((stars v ∩ (S 0 \ P.biUnion id)).card : ℝ) ≤ 3*μ*m^(1-κ) := by
  obtain ⟨P,sub,dis,cover,inside⟩ := deleted_family F S r _ legal
  refine ⟨P,sub,dis,?_⟩
  intro v
  have keep : S 0 \ P.biUnion id = S (lastRound N m κ) := by
    rw [cover]
    ext x
    have hx := @inside x
    simp only [mem_sdiff]
    tauto
  rw [keep]
  let s := survival N (lastRound N m κ)
  have mp : 0 < m := by linarith
  obtain ⟨floorLo,floorHi⟩ := lastRound_survival hN hm hk
  have spos : 0 < s := (Real.rpow_pos_of_pos mp _).trans_le floorLo
  have shi : s ≤ 2*m^(-κ) := by dsimp [s]; linarith
  have normPos := mul_pos hμ mp
  have norm := (div_le_one normPos).mpr (initial v)
  have up := (abs_le.mp (tracked v)).2
  change s*_ - s^2*_ ≤ s^2/2 at up
  have deg : ((stars v ∩ S (lastRound N m κ)).card : ℝ)/(μ*m) ≤ (3/2)*s := by
    apply le_of_mul_le_mul_left _ spos
    nlinarith only [up,mul_le_mul_of_nonneg_left norm (sq_nonneg s)]
  have dh := (div_le_iff₀ normPos).mp deg
  rw [sub_eq_add_neg,Real.rpow_add mp,Real.rpow_one]
  exact dh.trans (by nlinarith only [mul_le_mul_of_nonneg_right shi normPos.le])

end Overfull.TriangleRemoval
