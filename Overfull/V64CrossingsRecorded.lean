import Overfull.V64CrossingsSetting

/-! The recorded pairs of a sampled matching (TeX lines 2206–2218). In the
initial assignment a sample records the pair `(u,j)` when its edge at
`u ∈ U₁` crosses to label `j`. A matching records at most one pair at each
vertex, the expected number of recorded pairs is at most `120000` by the
first estimate of (4.3), and Markov's inequality gives samples of total
probability at least `3/4` with at most `480000` pairs each. -/

namespace Overfull.V64.Crossings

open Finset
open scoped Classical

variable {V E L ι : Type*}

/-- "Record a pair `(u,j)` when the sampled edge at `u ∈ U₁` crosses to label
`j`" (line 2206): the matching `N` has an edge at `u` whose other end has the
label `j`, different from the label of `u`. -/
def Records (G : Multigraph V E) (lab : V → L) (U₁ : Finset V) (N : Finset E) (z : V × L) :
    Prop :=
  z.1 ∈ U₁ ∧ ∃ e ∈ N, G.Incident z.1 e ∧ lab z.1 ≠ z.2 ∧ lab (otherEnd G e z.1) = z.2

/-- The pairs recorded by the matching `N`. -/
noncomputable def recorded [Fintype V] [Fintype L] (G : Multigraph V E) (lab : V → L)
    (U₁ : Finset V) (N : Finset E) : Finset (V × L) :=
  univ.filter (Records G lab U₁ N)

theorem mem_recorded [Fintype V] [Fintype L] {G : Multigraph V E} {lab : V → L}
    {U₁ : Finset V} {N : Finset E} {z : V × L} :
    z ∈ recorded G lab U₁ N ↔ Records G lab U₁ N z := by
  rw [recorded,mem_filter]
  exact and_iff_right (mem_univ z)

/-- "A matching records at most one pair at each vertex" (line 2207). -/
theorem records_unique {G : Multigraph V E} {lab : V → L} {U₁ : Finset V} {N : Finset E}
    (hN : G.IsMatching N) {u : V} {j j' : L} (h : Records G lab U₁ N (u,j))
    (h' : Records G lab U₁ N (u,j')) : j = j' := by
  obtain ⟨_,e,he,ie,_,le⟩ := h
  obtain ⟨_,f,hf,jf,_,lf⟩ := h'
  have eq : e = f := hN he hf ie jf
  subst eq
  exact le.symm.trans lf

/-- The recorded pairs of a matching correspond to its crossing edges at the
vertices of `U₁`. -/
theorem card_recorded [Fintype V] [Fintype E] [Fintype L] {G : Multigraph V E} (lab : V → L)
    (U₁ : Finset V) {N : Finset E} (hN : G.IsMatching N) :
    (recorded G lab U₁ N).card =
      ∑ u ∈ U₁, ((crossingAt G lab u).filter fun e => e ∈ N).card := by
  have maps : ∀ z ∈ recorded G lab U₁ N, z.1 ∈ U₁ := fun z hz => (mem_recorded.mp hz).1
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro u hu
  symm
  apply card_bij (fun e _ => (u,lab (otherEnd G e u)))
  · intro e he
    obtain ⟨hc,hn⟩ := mem_filter.mp he
    obtain ⟨inc,cross⟩ := mem_crossingAt.mp hc
    exact mem_filter.mpr ⟨mem_recorded.mpr
      ⟨hu,e,hn,inc,(crossing_iff_otherEnd G lab inc).mp cross,rfl⟩,rfl⟩
  · intro e he f hf _
    exact hN (mem_filter.mp he).2 (mem_filter.mp hf).2
      (mem_crossingAt.mp (mem_filter.mp he).1).1 (mem_crossingAt.mp (mem_filter.mp hf).1).1
  · intro z hz
    obtain ⟨hr,zu⟩ := mem_filter.mp hz
    obtain ⟨_,e,he,inc,ne,eq⟩ := mem_recorded.mp hr
    rw [zu] at inc ne eq
    have cross : Crossing G lab e := (crossing_iff_otherEnd G lab inc).mpr (by rw [eq]; exact ne)
    exact ⟨e,mem_filter.mpr ⟨mem_crossingAt.mpr ⟨inc,cross⟩,he⟩,Prod.ext zu.symm eq⟩

namespace Sampled

variable [Fintype V] [Fintype E] [Fintype L] [Fintype ι] {G : Multigraph V E} {D : ℕ}
  {M : ι → Finset E} {p : ι → ℝ}

/-- "Each crossing edge at `u` is sampled with probability `1/Δ`, so the
expected number of recorded pairs is `∑_{u ∈ U₁} d_×(u)/Δ`" (lines 2208–2212). -/
theorem expected_recorded (hS : Sampled G D M p) (lab : V → L) (U₁ : Finset V) :
    ∑ i, p i * ((recorded G lab U₁ (M i)).card : ℝ) =
      ∑ u ∈ U₁, (crossingDegree G lab u : ℝ) / D := by
  have term (i : ι) : p i * ((recorded G lab U₁ (M i)).card : ℝ) =
      ∑ u ∈ U₁, p i * (((crossingAt G lab u).filter fun e => e ∈ M i).card : ℝ) := by
    rw [card_recorded lab U₁ (hS.matching i),Nat.cast_sum,mul_sum]
  rw [sum_congr rfl fun i _ => term i,sum_comm]
  apply sum_congr rfl
  intro u _
  exact hS.expected_card (crossingAt G lab u)

/-- The expected number of recorded pairs is at most `120000`, by the first
estimate of (4.3) (line 2212). -/
theorem expected_recorded_le (hS : Sampled G D M p) (lab : V → L) (U₁ : Finset V)
    (h43 : ∑ u ∈ U₁, (crossingDegree G lab u : ℝ) ≤ 120000 * D) :
    ∑ i, p i * ((recorded G lab U₁ (M i)).card : ℝ) ≤ 120000 := by
  rw [hS.expected_recorded lab U₁,sum_congr rfl fun u _ => div_eq_mul_inv _ _,← sum_mul,
    ← div_eq_mul_inv,div_le_iff₀ hS.cast_pos]
  exact h43

end Sampled

/-- The samples with at most `480000` recorded pairs (line 2217). -/
noncomputable def fewSamples [Fintype V] [Fintype L] [Fintype ι] (G : Multigraph V E)
    (lab : V → L) (U₁ : Finset V) (M : ι → Finset E) : Finset ι :=
  univ.filter fun i => (recorded G lab U₁ (M i)).card ≤ 480000

/-- "Markov's inequality bounds the probability of more than `480000` pairs
by `120000/480000 = 1/4`. Thus samples of total probability at least `3/4`
have at most `480000` pairs each" (lines 2214–2217). -/
theorem Sampled.mass_fewSamples [Fintype V] [Fintype E] [Fintype L] [Fintype ι]
    {G : Multigraph V E} {D : ℕ} {M : ι → Finset E} {p : ι → ℝ} (hS : Sampled G D M p)
    (lab : V → L) (U₁ : Finset V)
    (h43 : ∑ u ∈ U₁, (crossingDegree G lab u : ℝ) ≤ 120000 * D) :
    3 / 4 ≤ mass p (fewSamples G lab U₁ M) := by
  have many : mass p (univ.filter fun i =>
      (480000 : ℝ) < ((recorded G lab U₁ (M i)).card : ℝ)) ≤ 1 / 4 := by
    have h := markov hS.nonneg (fun i => ((recorded G lab U₁ (M i)).card : ℝ))
      (fun i => Nat.cast_nonneg _) (by norm_num : (0 : ℝ) < 480000)
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 480000)] at h
    have e := hS.expected_recorded_le lab U₁ h43
    linarith
  have split := mass_filter_add_mass_filter_not p univ
    (fun i => (recorded G lab U₁ (M i)).card ≤ 480000)
  have same : (univ.filter fun i => ¬ (recorded G lab U₁ (M i)).card ≤ 480000) =
      univ.filter fun i => (480000 : ℝ) < ((recorded G lab U₁ (M i)).card : ℝ) := by
    apply filter_congr
    intro i _
    rw [not_le]
    exact_mod_cast Iff.rfl
  rw [same] at split
  have tot : mass p univ = 1 := hS.total
  unfold fewSamples
  linarith

end Overfull.V64.Crossings
