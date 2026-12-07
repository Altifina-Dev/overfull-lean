import Overfull.V64CrossingsRecorded
import Overfull.V64CrossingsConstants

/-! One stage of the selection of `W` and of the list `ℬ` of required pairs
(TeX lines 2220–2241). At a stage, `β` is the total probability of the
samples under consideration that contain every pair of `ℬ`, and `W` consists
of the vertices named in `ℬ` together with the vertices of `U₁` whose
initial crossing degree exceeds `δΔ/2`. The file proves the bound
`|W| ≤ 480000 + 240000/δ` and the step of the procedure: if the stopping
rule fails, a further pair at `W` occurs together with `ℬ` with probability
at least `β/(2k|W|)`, and it names a vertex of `U₁` not yet named. -/

namespace Overfull.V64.Crossings

open Finset
open scoped Classical

variable {V E L ι : Type*}

theorem nonempty_of_mass_pos {p : ι → ℝ} {A : Finset ι} (h : 0 < mass p A) : A.Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  rw [hne,mass,sum_empty] at h
  exact lt_irrefl _ h

theorem mass_biUnion_le {κ : Type*} {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (C : Finset κ)
    (A : κ → Finset ι) : mass p (C.biUnion A) ≤ ∑ z ∈ C, mass p (A z) := by
  induction C using Finset.induction_on with
  | empty =>
    rw [biUnion_empty,sum_empty,mass,sum_empty]
  | insert a s ha ih =>
    rw [biUnion_insert,sum_insert ha]
    exact (mass_union_le hp _ _).trans (add_le_add_right ih _)

/-- The samples under consideration that contain every pair of the list `ℬ`
(line 2221). The samples under consideration are those with at most `480000`
recorded pairs (line 2217). -/
noncomputable def stageSamples [Fintype V] [Fintype L] [Fintype ι] (G : Multigraph V E)
    (lab : V → L) (U₁ : Finset V) (M : ι → Finset E) (ℬ : Finset (V × L)) : Finset ι :=
  (fewSamples G lab U₁ M).filter fun i => ℬ ⊆ recorded G lab U₁ (M i)

/-- "Let `β` be the total probability of the samples containing every pair
in `ℬ`" (line 2221). -/
noncomputable def stageBeta [Fintype V] [Fintype L] [Fintype ι] (G : Multigraph V E)
    (lab : V → L) (U₁ : Finset V) (M : ι → Finset E) (p : ι → ℝ) (ℬ : Finset (V × L)) : ℝ :=
  mass p (stageSamples G lab U₁ M ℬ)

/-- The vertices of `U₁` whose initial crossing degree exceeds `δΔ/2`
(line 2225). -/
noncomputable def heavy [Fintype E] (G : Multigraph V E) (lab : V → L) (U₁ : Finset V) (D : ℕ)
    (δ : ℝ) : Finset V :=
  U₁.filter fun u => δ * D / 2 < (crossingDegree G lab u : ℝ)

/-- "Let `W` contain every vertex named in `ℬ`, together with every vertex of
`U₁` whose initial crossing degree exceeds `δΔ/2`" (lines 2224–2226). -/
noncomputable def stageW [Fintype V] [Fintype E] [Fintype L] [Fintype ι] (G : Multigraph V E)
    (lab : V → L) (U₁ : Finset V) (D : ℕ) (M : ι → Finset E) (p : ι → ℝ)
    (ℬ : Finset (V × L)) : Finset V :=
  ℬ.image Prod.fst ∪ heavy G lab U₁ D (deltaOf (stageBeta G lab U₁ M p ℬ))

/-- The samples that contain `ℬ` and have no other recorded pair at `W`
(line 2234). -/
noncomputable def stopSamples [Fintype V] [Fintype E] [Fintype L] [Fintype ι]
    (G : Multigraph V E) (lab : V → L) (U₁ : Finset V) (D : ℕ) (M : ι → Finset E) (p : ι → ℝ)
    (ℬ : Finset (V × L)) : Finset ι :=
  (stageSamples G lab U₁ M ℬ).filter fun i =>
    ∀ z ∈ recorded G lab U₁ (M i), z.1 ∈ stageW G lab U₁ D M p ℬ → z ∈ ℬ

theorem stageSamples_insert [Fintype V] [Fintype L] [Fintype ι] (G : Multigraph V E)
    (lab : V → L) (U₁ : Finset V) (M : ι → Finset E) (z : V × L) (ℬ : Finset (V × L)) :
    stageSamples G lab U₁ M (insert z ℬ) =
      (stageSamples G lab U₁ M ℬ).filter fun i => z ∈ recorded G lab U₁ (M i) := by
  ext i
  simp only [stageSamples,mem_filter,insert_subset_iff]
  tauto

/-- "Each vertex of the latter kind contributes more than `δΔ/2` to the sum
in (4.3), which is at most `120000Δ`. There are therefore at most
`240000/δ` such vertices" (lines 2226–2230). -/
theorem card_heavy_le [Fintype E] {G : Multigraph V E} {lab : V → L} {U₁ : Finset V} {D : ℕ}
    (hD : 0 < D) (h43 : ∑ u ∈ U₁, (crossingDegree G lab u : ℝ) ≤ 120000 * D) {δ : ℝ}
    (hδ : 0 < δ) : ((heavy G lab U₁ D δ).card : ℝ) ≤ 240000 / δ := by
  have Dpos : (0 : ℝ) < D := by exact_mod_cast hD
  have each : ∀ u ∈ heavy G lab U₁ D δ, δ * D / 2 ≤ (crossingDegree G lab u : ℝ) :=
    fun u hu => (mem_filter.mp hu).2.le
  have s1 := card_nsmul_le_sum (heavy G lab U₁ D δ) (fun u => (crossingDegree G lab u : ℝ))
    (δ * D / 2) each
  rw [nsmul_eq_mul] at s1
  have s2 : ∑ u ∈ heavy G lab U₁ D δ, (crossingDegree G lab u : ℝ) ≤
      ∑ u ∈ U₁, (crossingDegree G lab u : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  rw [le_div_iff₀ hδ]
  have h : ((heavy G lab U₁ D δ).card : ℝ) * δ * D ≤ 240000 * D := by linarith
  exact le_of_mul_le_mul_right h Dpos

section

variable [Fintype V] [Fintype E] [Fintype L] [Fintype ι] {G : Multigraph V E} {lab : V → L}
  {U₁ : Finset V} {D : ℕ} {M : ι → Finset E} {p : ι → ℝ} {ℬ : Finset (V × L)}

omit [Fintype E] in
/-- A stage of positive probability has a sample under consideration that
contains `ℬ`. -/
theorem exists_sample_of_beta_pos (h : 0 < stageBeta G lab U₁ M p ℬ) :
    ∃ i, (recorded G lab U₁ (M i)).card ≤ 480000 ∧ ℬ ⊆ recorded G lab U₁ (M i) := by
  obtain ⟨i,hi⟩ := nonempty_of_mass_pos h
  obtain ⟨hf,hb⟩ := mem_filter.mp hi
  exact ⟨i,(mem_filter.mp hf).2,hb⟩

/-- "The list names at most `480000` others, giving
`|W| ≤ 480000 + 240000/δ`" (lines 2231–2232). -/
theorem card_stageW_le (hS : Sampled G D M p)
    (h43 : ∑ u ∈ U₁, (crossingDegree G lab u : ℝ) ≤ 120000 * D)
    (hβ : 0 < stageBeta G lab U₁ M p ℬ) :
    ((stageW G lab U₁ D M p ℬ).card : ℝ) ≤ wBound (stageBeta G lab U₁ M p ℬ) := by
  obtain ⟨i,few,sub⟩ := exists_sample_of_beta_pos hβ
  have named : (ℬ.image Prod.fst).card ≤ 480000 :=
    card_image_le.trans ((card_le_card sub).trans few)
  have hv := card_heavy_le (G := G) (lab := lab) hS.pos h43 (deltaOf_pos hβ)
  have un := card_union_le (ℬ.image Prod.fst)
    (heavy G lab U₁ D (deltaOf (stageBeta G lab U₁ M p ℬ)))
  have c1 : ((stageW G lab U₁ D M p ℬ).card : ℝ) ≤ ((ℬ.image Prod.fst).card : ℝ) +
      ((heavy G lab U₁ D (deltaOf (stageBeta G lab U₁ M p ℬ))).card : ℝ) := by
    exact_mod_cast un
  have c2 : ((ℬ.image Prod.fst).card : ℝ) ≤ 480000 := by exact_mod_cast named
  unfold wBound
  linarith

omit [Fintype E] in
private theorem addition_aux (hS : Sampled G D M p) (ℬ : Finset (V × L)) (W : Finset V)
    (hβ : 0 < stageBeta G lab U₁ M p ℬ)
    (hstop : ¬ stageBeta G lab U₁ M p ℬ / 2 ≤ mass p ((stageSamples G lab U₁ M ℬ).filter
      fun i => ∀ z ∈ recorded G lab U₁ (M i), z.1 ∈ W → z ∈ ℬ)) :
    ∃ z : V × L, z ∉ ℬ ∧ z.1 ∈ W ∧ (∀ j, (z.1,j) ∉ ℬ) ∧ z.1 ∈ U₁ ∧
      stageBeta G lab U₁ M p ℬ / (2 * Fintype.card L * W.card) ≤
        stageBeta G lab U₁ M p (insert z ℬ) := by
  obtain ⟨C,hC⟩ : ∃ C : Finset (V × L),
      C = (W ×ˢ (univ : Finset L)).filter fun z => z ∉ ℬ := ⟨_,rfl⟩
  obtain ⟨T,hT⟩ : ∃ T : Finset ι, T = (stageSamples G lab U₁ M ℬ).filter fun i =>
      ∀ z ∈ recorded G lab U₁ (M i), z.1 ∈ W → z ∈ ℬ := ⟨_,rfl⟩
  rw [← hT] at hstop
  have memC (z : V × L) : z ∈ C ↔ z.1 ∈ W ∧ z ∉ ℬ := by
    rw [hC,mem_filter,mem_product]
    exact and_congr_left fun _ => and_iff_left (mem_univ _)
  have cover : stageSamples G lab U₁ M ℬ \ T ⊆
      C.biUnion fun z => stageSamples G lab U₁ M (insert z ℬ) := by
    intro i hi
    obtain ⟨hiS,hnot⟩ := mem_sdiff.mp hi
    have ex : ∃ z ∈ recorded G lab U₁ (M i), z.1 ∈ W ∧ z ∉ ℬ := by
      by_contra none
      apply hnot
      rw [hT]
      refine mem_filter.mpr ⟨hiS,fun z hz zW => ?_⟩
      by_contra zB
      exact none ⟨z,hz,zW,zB⟩
    obtain ⟨z,hz,zW,zB⟩ := ex
    refine mem_biUnion.mpr ⟨z,(memC z).mpr ⟨zW,zB⟩,?_⟩
    rw [stageSamples_insert]
    exact mem_filter.mpr ⟨hiS,hz⟩
  have e1 : stageBeta G lab U₁ M p ℬ = mass p (stageSamples G lab U₁ M ℬ) := rfl
  have e2 : ∑ z ∈ C, stageBeta G lab U₁ M p (insert z ℬ) =
      ∑ z ∈ C, mass p (stageSamples G lab U₁ M (insert z ℬ)) := rfl
  have big : stageBeta G lab U₁ M p ℬ / 2 < ∑ z ∈ C, stageBeta G lab U₁ M p (insert z ℬ) := by
    have h1 := mass_sdiff_ge hS.nonneg (stageSamples G lab U₁ M ℬ) T
    have h2 := (mass_mono hS.nonneg cover).trans (mass_biUnion_le hS.nonneg C _)
    have h3 := not_le.mp hstop
    linarith
  have Cne : C.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne,sum_empty] at big
    linarith
  obtain ⟨z₀,hz₀⟩ := Cne
  have WposR : (0 : ℝ) < W.card := by
    exact_mod_cast card_pos.mpr ⟨z₀.1,((memC z₀).mp hz₀).1⟩
  have LposR : (0 : ℝ) < Fintype.card L := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨z₀.2⟩
  have den : (0 : ℝ) < 2 * Fintype.card L * W.card := by positivity
  have cardC : (C.card : ℝ) ≤ W.card * Fintype.card L := by
    have le : C.card ≤ W.card * Fintype.card L := by
      rw [hC]
      calc ((W ×ˢ (univ : Finset L)).filter fun z => z ∉ ℬ).card
          ≤ (W ×ˢ (univ : Finset L)).card := card_le_card (filter_subset _ _)
        _ = W.card * Fintype.card L := by rw [card_product,card_univ]
    exact_mod_cast le
  have avg : ∑ _z ∈ C, stageBeta G lab U₁ M p ℬ / (2 * Fintype.card L * W.card) ≤
      ∑ z ∈ C, stageBeta G lab U₁ M p (insert z ℬ) := by
    rw [sum_const,nsmul_eq_mul]
    have step : (C.card : ℝ) * (stageBeta G lab U₁ M p ℬ / (2 * Fintype.card L * W.card)) ≤
        stageBeta G lab U₁ M p ℬ / 2 := by
      rw [← mul_div_assoc,div_le_iff₀ den]
      nlinarith [mul_le_mul_of_nonneg_right cardC hβ.le]
    linarith
  obtain ⟨z,zC,hz⟩ := exists_le_of_sum_le ⟨z₀,hz₀⟩ avg
  obtain ⟨zW,zB⟩ := (memC z).mp zC
  have pos : 0 < stageBeta G lab U₁ M p (insert z ℬ) := lt_of_lt_of_le (div_pos hβ den) hz
  obtain ⟨i,_,sub⟩ := exists_sample_of_beta_pos pos
  have zrec : Records G lab U₁ (M i) z := mem_recorded.mp (sub (mem_insert_self z ℬ))
  refine ⟨z,zB,zW,?_,zrec.1,hz⟩
  intro j hj
  have jrec : Records G lab U₁ (M i) (z.1,j) := mem_recorded.mp (sub (mem_insert_of_mem hj))
  have eq : j = z.2 := records_unique (hS.matching i) jrec zrec
  rw [eq] at hj
  exact zB hj

/-- The step of the procedure (lines 2234–2241). "If this fails, samples of
probability greater than `β/2` contain an additional pair at `W`. There are
at most `k|W|` possible additional pairs. One therefore occurs together with
`ℬ` with probability at least `β/(2k|W|)`. It names a vertex of `U₁` not yet
named in `ℬ`, since a sample cannot record two different pairs at the same
vertex." Here `k` is the number of labels. -/
theorem exists_addition (hS : Sampled G D M p) (hβ : 0 < stageBeta G lab U₁ M p ℬ)
    (hstop : ¬ stageBeta G lab U₁ M p ℬ / 2 ≤ mass p (stopSamples G lab U₁ D M p ℬ)) :
    ∃ z : V × L, z ∉ ℬ ∧ z.1 ∈ stageW G lab U₁ D M p ℬ ∧ (∀ j, (z.1,j) ∉ ℬ) ∧ z.1 ∈ U₁ ∧
      stageBeta G lab U₁ M p ℬ / (2 * Fintype.card L * (stageW G lab U₁ D M p ℬ).card) ≤
        stageBeta G lab U₁ M p (insert z ℬ) :=
  addition_aux hS ℬ _ hβ hstop

end

end Overfull.V64.Crossings
