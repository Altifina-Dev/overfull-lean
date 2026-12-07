import Overfull.V64CrossingsStages

/-! The selection of `W` and of the list `ℬ` (TeX lines 2220–2251). The
procedure starts with the empty list and adds one pair at each stage at
which the stopping rule fails. After `480000` additions a sample containing
`ℬ` has no additional pair, so the procedure stops by then. The final `β`
is at least the absolute constant `betaMin`, and `|W|` is at most the
absolute constant `wMax`. The predicate `Selection` records the outcome,
and the lemmas after it give the properties of the final `ℬ`, `W`, `β`
that the paper uses afterwards. -/

namespace Overfull.V64.Crossings

open Finset
open scoped Classical

variable {V E L ι : Type*} [Fintype V] [Fintype E] [Fintype L] [Fintype ι]
  {G : Multigraph V E} {lab : V → L} {U₁ : Finset V} {D : ℕ} {M : ι → Finset E} {p : ι → ℝ}

/-- The outcome of the selection procedure for the list `ℬ`: it has at most
`480000` pairs, its probability `β` is at least the absolute constant
`betaMin`, and the stopping rule holds: "samples of probability at least
`β/2` contain `ℬ` and have no other recorded pair at `W`" (line 2234). -/
structure Selection (G : Multigraph V E) (lab : V → L) (U₁ : Finset V) (D : ℕ)
    (M : ι → Finset E) (p : ι → ℝ) (ℬ : Finset (V × L)) : Prop where
  card_le : ℬ.card ≤ 480000
  beta_ge : betaMin ≤ stageBeta G lab U₁ M p ℬ
  stop : stageBeta G lab U₁ M p ℬ / 2 ≤ mass p (stopSamples G lab U₁ D M p ℬ)

/-- The procedure from a list with `n` pairs and `β ≥ betaFloor n`, with `m`
further additions allowed. "After `480000` additions, a sample containing
`ℬ` can have no additional pair, so the procedure must have stopped by
then" (lines 2242–2244). "At each addition `β` is replaced by at least
`β/(2k(480000+240000/δ))`, an increasing positive function of `β > 0`, with
`k ≤ 5`" (lines 2247–2249). -/
private theorem selection_aux (hS : Sampled G D M p) (hL : Fintype.card L ≤ 5)
    (h43 : ∑ u ∈ U₁, (crossingDegree G lab u : ℝ) ≤ 120000 * D) :
    ∀ m n : ℕ, m + n = 480000 → ∀ ℬ : Finset (V × L), ℬ.card = n →
      betaFloor n ≤ stageBeta G lab U₁ M p ℬ →
      ∃ ℬ' : Finset (V × L), Selection G lab U₁ D M p ℬ' := by
  intro m
  induction m with
  | zero =>
    intro n hn ℬ hc hb
    have n_eq : n = 480000 := by omega
    subst n_eq
    have pos := (betaFloor_pos 480000).trans_le hb
    have same : stopSamples G lab U₁ D M p ℬ = stageSamples G lab U₁ M ℬ := by
      apply filter_true_of_mem
      intro i hi z hz _
      obtain ⟨hf,sub⟩ := mem_filter.mp hi
      have few : (recorded G lab U₁ (M i)).card ≤ 480000 := (mem_filter.mp hf).2
      have eq : ℬ = recorded G lab U₁ (M i) :=
        eq_of_subset_of_card_le sub (by rw [hc]; exact few)
      rw [eq]
      exact hz
    refine ⟨ℬ,hc.le,hb,?_⟩
    rw [same]
    change stageBeta G lab U₁ M p ℬ / 2 ≤ stageBeta G lab U₁ M p ℬ
    linarith
  | succ m ih =>
    intro n hn ℬ hc hb
    have pos := (betaFloor_pos n).trans_le hb
    by_cases stop : stageBeta G lab U₁ M p ℬ / 2 ≤ mass p (stopSamples G lab U₁ D M p ℬ)
    · exact ⟨ℬ,by omega,(betaFloor_anti (by omega : n ≤ 480000)).trans hb,stop⟩
    · obtain ⟨z,zB,zW,_,_,hz⟩ := exists_addition hS pos stop
      apply ih (n + 1) (by omega) (insert z ℬ) (by rw [card_insert_of_notMem zB,hc])
      have wle := card_stageW_le hS h43 pos
      have Wpos : (0 : ℝ) < (stageW G lab U₁ D M p ℬ).card := by
        exact_mod_cast card_pos.mpr ⟨z.1,zW⟩
      have Lpos : (0 : ℝ) < Fintype.card L := by
        exact_mod_cast Fintype.card_pos_iff.mpr ⟨z.2⟩
      have L5 : (Fintype.card L : ℝ) ≤ 5 := by exact_mod_cast hL
      have prod : (Fintype.card L : ℝ) * (stageW G lab U₁ D M p ℬ).card ≤
          5 * wBound (stageBeta G lab U₁ M p ℬ) :=
        mul_le_mul L5 wle Wpos.le (by norm_num)
      have step : betaStep (stageBeta G lab U₁ M p ℬ) ≤ stageBeta G lab U₁ M p ℬ /
          (2 * Fintype.card L * (stageW G lab U₁ D M p ℬ).card) := by
        unfold betaStep
        exact div_le_div_of_nonneg_left pos.le (by positivity) (by linarith)
      rw [betaFloor_succ]
      exact (betaStep_mono (betaFloor_pos n) hb).trans (step.trans hz)

/-- The selection of the list `ℬ` (lines 2220–2251). In the abstract setting
of a multigraph with labelled vertices, at most five labels, a set `U₁` of
vertices with `∑_{u ∈ U₁} d_×(u) ≤ 120000Δ`, and sampled matchings in which
every edge has probability `1/Δ`, the procedure stops with a list `ℬ` of at
most `480000` pairs whose probability `β` is at least the absolute constant
`betaMin`. -/
theorem exists_selection (hS : Sampled G D M p) (lab : V → L) (U₁ : Finset V)
    (hL : Fintype.card L ≤ 5)
    (h43 : ∑ u ∈ U₁, (crossingDegree G lab u : ℝ) ≤ 120000 * D) :
    ∃ ℬ : Finset (V × L), Selection G lab U₁ D M p ℬ := by
  apply selection_aux hS hL h43 480000 0 rfl ∅ card_empty
  have few := hS.mass_fewSamples lab U₁ h43
  have same : stageSamples G lab U₁ M ∅ = fewSamples G lab U₁ M :=
    filter_true_of_mem fun i _ => empty_subset _
  rw [betaFloor_zero,stageBeta,same]
  exact few

namespace Selection

variable {ℬ : Finset (V × L)}

theorem beta_pos (h : Selection G lab U₁ D M p ℬ) : 0 < stageBeta G lab U₁ M p ℬ :=
  betaMin_pos.trans_le h.beta_ge

theorem beta_le_one (_h : Selection G lab U₁ D M p ℬ) (hS : Sampled G D M p) :
    stageBeta G lab U₁ M p ℬ ≤ 1 :=
  mass_le_one hS.nonneg hS.total _

/-- `θ ≥ thetaMin`, an absolute positive constant (line 2250). -/
theorem theta_ge (h : Selection G lab U₁ D M p ℬ) :
    thetaMin ≤ thetaOf (stageBeta G lab U₁ M p ℬ) :=
  thetaMin_le h.beta_ge

/-- `δ ≥ deltaMin`, an absolute positive constant (line 2250). -/
theorem delta_ge (h : Selection G lab U₁ D M p ℬ) :
    deltaMin ≤ deltaOf (stageBeta G lab U₁ M p ℬ) :=
  deltaMin_le h.beta_ge

/-- Every pair of the final list names a vertex of `U₁` and a label other
than the initial label of that vertex. -/
theorem named (h : Selection G lab U₁ D M p ℬ) {z : V × L} (hz : z ∈ ℬ) :
    z.1 ∈ U₁ ∧ lab z.1 ≠ z.2 := by
  obtain ⟨i,_,sub⟩ := exists_sample_of_beta_pos h.beta_pos
  obtain ⟨hu,_,_,_,ne,_⟩ := mem_recorded.mp (sub hz)
  exact ⟨hu,ne⟩

/-- The final list names each vertex at most once: "a sample cannot record
two different pairs at the same vertex" (line 2241). -/
theorem unique (h : Selection G lab U₁ D M p ℬ) (hS : Sampled G D M p) {u : V} {j j' : L}
    (hj : (u,j) ∈ ℬ) (hj' : (u,j') ∈ ℬ) : j = j' := by
  obtain ⟨i,_,sub⟩ := exists_sample_of_beta_pos h.beta_pos
  exact records_unique (hS.matching i) (mem_recorded.mp (sub hj)) (mem_recorded.mp (sub hj'))

/-- `W ⊆ U₁` (line 2200). -/
theorem W_subset (h : Selection G lab U₁ D M p ℬ) : stageW G lab U₁ D M p ℬ ⊆ U₁ := by
  intro u hu
  rcases mem_union.mp hu with hn | hh
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    exact (h.named hz).1
  · exact (mem_filter.mp hh).1

/-- Every vertex named in the final list belongs to `W`. -/
theorem named_mem_W (_h : Selection G lab U₁ D M p ℬ) {z : V × L} (hz : z ∈ ℬ) :
    z.1 ∈ stageW G lab U₁ D M p ℬ :=
  mem_union_left _ (mem_image_of_mem Prod.fst hz)

/-- `|W| ≤ 480000 + 240000/δ` for the final list (line 2232). -/
theorem card_W_le (h : Selection G lab U₁ D M p ℬ) (hS : Sampled G D M p)
    (h43 : ∑ u ∈ U₁, (crossingDegree G lab u : ℝ) ≤ 120000 * D) :
    ((stageW G lab U₁ D M p ℬ).card : ℝ) ≤
      480000 + 240000 / deltaOf (stageBeta G lab U₁ M p ℬ) :=
  card_stageW_le hS h43 h.beta_pos

/-- "`|W|` has an absolute upper bound" (line 2251). -/
theorem card_W_le_wMax (h : Selection G lab U₁ D M p ℬ) (hS : Sampled G D M p)
    (h43 : ∑ u ∈ U₁, (crossingDegree G lab u : ℝ) ≤ 120000 * D) :
    (stageW G lab U₁ D M p ℬ).card ≤ wMax :=
  le_wMax h.beta_ge (card_stageW_le hS h43 h.beta_pos)

/-- A vertex of `U₁` outside `W` has initial crossing degree at most `δΔ/2`
(line 2263). -/
theorem light (_h : Selection G lab U₁ D M p ℬ) {u : V} (hu : u ∈ U₁)
    (hW : u ∉ stageW G lab U₁ D M p ℬ) :
    (crossingDegree G lab u : ℝ) ≤ deltaOf (stageBeta G lab U₁ M p ℬ) * D / 2 := by
  by_contra big
  exact hW (mem_union_right _ (mem_filter.mpr ⟨hu,not_le.mp big⟩))

end Selection

/-- Summary of the selection (lines 2206–2251): the final `ℬ`, `W`, `β`
with the properties used afterwards. The constants `betaMin > 0` and `wMax`
depend on nothing; `θ = thetaOf β ≥ thetaMin > 0` and
`δ = deltaOf β ≥ deltaMin > 0` follow from `betaMin ≤ β`. -/
theorem selection_summary (hS : Sampled G D M p) (lab : V → L) (U₁ : Finset V)
    (hL : Fintype.card L ≤ 5)
    (h43 : ∑ u ∈ U₁, (crossingDegree G lab u : ℝ) ≤ 120000 * D) :
    ∃ (ℬ : Finset (V × L)) (W : Finset V) (β : ℝ),
      Selection G lab U₁ D M p ℬ ∧
      β = stageBeta G lab U₁ M p ℬ ∧ W = stageW G lab U₁ D M p ℬ ∧
      betaMin ≤ β ∧ β ≤ 1 ∧ ℬ.card ≤ 480000 ∧
      (∀ z ∈ ℬ, z.1 ∈ U₁ ∧ lab z.1 ≠ z.2 ∧ z.1 ∈ W) ∧
      (∀ u j j', (u,j) ∈ ℬ → (u,j') ∈ ℬ → j = j') ∧
      W ⊆ U₁ ∧ (W.card : ℝ) ≤ 480000 + 240000 / deltaOf β ∧ W.card ≤ wMax ∧
      (∀ u ∈ U₁, u ∉ W → (crossingDegree G lab u : ℝ) ≤ deltaOf β * D / 2) ∧
      β / 2 ≤ mass p (stopSamples G lab U₁ D M p ℬ) := by
  obtain ⟨ℬ,h⟩ := exists_selection hS lab U₁ hL h43
  exact ⟨ℬ,_,_,h,rfl,rfl,h.beta_ge,h.beta_le_one hS,h.card_le,
    fun z hz => ⟨(h.named hz).1,(h.named hz).2,h.named_mem_W hz⟩,
    fun _ _ _ hj hj' => h.unique hS hj hj',h.W_subset,h.card_W_le hS h43,
    h.card_W_le_wMax hS h43,fun _ hu hW => h.light hu hW,h.stop⟩

end Overfull.V64.Crossings
