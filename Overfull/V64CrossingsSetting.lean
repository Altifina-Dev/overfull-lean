import Overfull.V64MatchingDistribution

/-! The abstract setting for the middle part of the proof of Theorem 4.1
(subsections "Choosing the exceptional vertices" and "Coloring the crossings
at the vertices of W", TeX lines 2198–2429).

The multigraph `G` stands for the detached graph `J*`. Its vertices are
assigned to labels by a function `lab`, and an edge crosses if its two ends
have different labels (line 2162). The sampled matchings are a finite family
`M` of matchings of `G` with nonnegative weights `p` of total one in which
every edge has probability `1/Δ`; this is the predicate `Sampled`. A finite
distribution is a weight function on a `Fintype`, the probability of a set
of samples is the sum `mass` of its weights, and an expectation is a
weighted sum. The file also contains Markov's inequality for such sums and
the two facts on the expected number of sampled edges in a given set of
edges that the paper uses each time it says that every edge occurs with
probability `1/Δ`. -/

namespace Overfull.V64.Crossings

open Finset
open scoped Classical

variable {V E L ι : Type*}

/-- The end of the edge `e` other than `v`. -/
noncomputable def otherEnd (G : Multigraph V E) (e : E) (v : V) : V :=
  if v = (G.ends e).1 then (G.ends e).2 else (G.ends e).1

theorem otherEnd_ne (G : Multigraph V E) {e : E} {v : V} (h : G.Incident v e) :
    otherEnd G e v ≠ v := by
  unfold otherEnd
  rcases h with h | h
  · rw [ite_eq_left h]
    exact fun eq => G.loopless e (h.symm.trans eq.symm)
  · have ne : v ≠ (G.ends e).1 := fun eq => G.loopless e (eq.symm.trans h)
    rw [ite_eq_right ne]
    exact fun eq => ne eq.symm

theorem incident_otherEnd (G : Multigraph V E) (e : E) (v : V) :
    G.Incident (otherEnd G e v) e := by
  unfold otherEnd
  by_cases h : v = (G.ends e).1
  · rw [ite_eq_left h]
    exact Or.inr rfl
  · rw [ite_eq_right h]
    exact Or.inl rfl

/-- The two ends of an edge at `v` are `v` and `otherEnd G e v`. -/
theorem ends_eq_of_incident (G : Multigraph V E) {e : E} {v : V} (h : G.Incident v e) :
    G.ends e = (v, otherEnd G e v) ∨ G.ends e = (otherEnd G e v, v) := by
  unfold otherEnd
  rcases h with h | h
  · rw [ite_eq_left h]
    exact Or.inl (Prod.ext h.symm rfl)
  · have ne : v ≠ (G.ends e).1 := fun eq => G.loopless e (eq.symm.trans h)
    rw [ite_eq_right ne]
    exact Or.inr (Prod.ext rfl h.symm)

/-- A vertex incident with `e` is `v` or the other end. -/
theorem eq_or_eq_otherEnd (G : Multigraph V E) {e : E} {v w : V} (hv : G.Incident v e)
    (hw : G.Incident w e) : w = v ∨ w = otherEnd G e v := by
  rcases ends_eq_of_incident G hv with eq | eq <;> rcases hw with h | h <;> rw [eq] at h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr h
  · exact Or.inl h

/-- An edge crosses if its ends have different labels (line 2162). -/
def Crossing (G : Multigraph V E) (lab : V → L) (e : E) : Prop :=
  lab (G.ends e).1 ≠ lab (G.ends e).2

theorem crossing_iff_otherEnd (G : Multigraph V E) (lab : V → L) {e : E} {v : V}
    (h : G.Incident v e) : Crossing G lab e ↔ lab v ≠ lab (otherEnd G e v) := by
  unfold Crossing
  rcases ends_eq_of_incident G h with eq | eq <;> rw [eq]
  exact ne_comm

/-- The crossing edges at a vertex. -/
noncomputable def crossingAt [Fintype E] (G : Multigraph V E) (lab : V → L) (v : V) :
    Finset E :=
  (G.incidentEdges v).filter (Crossing G lab)

theorem mem_crossingAt [Fintype E] {G : Multigraph V E} {lab : V → L} {v : V} {e : E} :
    e ∈ crossingAt G lab v ↔ G.Incident v e ∧ Crossing G lab e := by
  rw [crossingAt,mem_filter,G.mem_incidentEdges]

/-- The crossing degree `d_×(v)`: the degree of `v` in the crossing subgraph
(line 2164). -/
noncomputable def crossingDegree [Fintype E] (G : Multigraph V E) (lab : V → L) (v : V) : ℕ :=
  (crossingAt G lab v).card

theorem crossingDegree_le_degree [Fintype E] (G : Multigraph V E) (lab : V → L) (v : V) :
    crossingDegree G lab v ≤ G.degree v :=
  card_le_card (filter_subset _ _)

/-- The total probability of a set of samples. -/
def mass (p : ι → ℝ) (A : Finset ι) : ℝ := ∑ i ∈ A, p i

theorem mass_nonneg {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (A : Finset ι) : 0 ≤ mass p A :=
  sum_nonneg fun i _ => hp i

theorem mass_mono {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) {A B : Finset ι} (h : A ⊆ B) :
    mass p A ≤ mass p B :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => hp i

theorem mass_union_le {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (A B : Finset ι) :
    mass p (A ∪ B) ≤ mass p A + mass p B := by
  unfold mass
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => hp i)

/-- Removing a set of samples lowers the probability by at most its own. -/
theorem mass_sdiff_ge {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (A B : Finset ι) :
    mass p A - mass p B ≤ mass p (A \ B) := by
  have cover : A ⊆ (A \ B) ∪ B := by
    intro i hi
    by_cases hb : i ∈ B
    · exact mem_union_right _ hb
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hb⟩)
  have h := (mass_mono hp cover).trans (mass_union_le hp (A \ B) B)
  linarith

theorem mass_le_one [Fintype ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (A : Finset ι) : mass p A ≤ 1 :=
  (mass_mono hp (subset_univ A)).trans_eq total

theorem mass_filter_add_mass_filter_not (p : ι → ℝ) (A : Finset ι) (P : ι → Prop)
    [DecidablePred P] :
    mass p (A.filter P) + mass p (A.filter fun i => ¬ P i) = mass p A :=
  sum_filter_add_sum_filter_not A P p

/-- Markov's inequality for a finite distribution. -/
theorem markov [Fintype ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (X : ι → ℝ) (hX : ∀ i, 0 ≤ X i)
    {c : ℝ} (hc : 0 < c) :
    mass p (univ.filter fun i => c < X i) ≤ (∑ i, p i * X i) / c := by
  rw [le_div_iff₀ hc,mass,sum_mul,sum_filter]
  apply sum_le_sum
  intro i _
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left h.le (hp i)
  · exact mul_nonneg (hp i) (hX i)

/-- The sampled matchings (lines 2042–2053 and 2074–2076): a finite family of
matchings of `G` with nonnegative weights of total one, in which every edge
occurs with probability `1/Δ`. -/
structure Sampled [Fintype ι] (G : Multigraph V E) (D : ℕ) (M : ι → Finset E) (p : ι → ℝ) :
    Prop where
  pos : 0 < D
  matching : ∀ i, G.IsMatching (M i)
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  edge : ∀ e, ∑ i, (if e ∈ M i then p i else 0) = 1 / (D : ℝ)

namespace Sampled

variable [Fintype ι] {G : Multigraph V E} {D : ℕ} {M : ι → Finset E} {p : ι → ℝ}

theorem cast_pos (hS : Sampled G D M p) : (0 : ℝ) < D := by
  exact_mod_cast hS.pos

/-- Each edge occurs with probability `1/Δ`, so the expected number of
sampled edges in a set `F` of edges is `|F|/Δ`. -/
theorem expected_card (hS : Sampled G D M p) (F : Finset E) :
    ∑ i, p i * ((F.filter fun e => e ∈ M i).card : ℝ) = (F.card : ℝ) / D := by
  have term (i : ι) : p i * ((F.filter fun e => e ∈ M i).card : ℝ) =
      ∑ e ∈ F, (if e ∈ M i then p i else 0) := by
    rw [natCast_card_filter,mul_sum]
    apply sum_congr rfl
    intro e _
    split_ifs
    · exact mul_one _
    · exact mul_zero _
  rw [sum_congr rfl fun i _ => term i,sum_comm,sum_congr rfl fun e _ => hS.edge e,sum_const,
    nsmul_eq_mul,mul_one_div]

/-- The probability that the sampled matching uses an edge of `F` is at most
`|F|/Δ`. -/
theorem mass_meets_le (hS : Sampled G D M p) (F : Finset E) :
    mass p (univ.filter fun i => ∃ e ∈ F, e ∈ M i) ≤ (F.card : ℝ) / D := by
  rw [← hS.expected_card F,mass,sum_filter]
  apply sum_le_sum
  intro i _
  split_ifs with h
  · obtain ⟨e,he,hm⟩ := h
    have one : (1 : ℝ) ≤ ((F.filter fun e => e ∈ M i).card : ℝ) := by
      exact_mod_cast card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hm⟩⟩
    calc p i = p i * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left one (hS.nonneg i)
  · exact mul_nonneg (hS.nonneg i) (Nat.cast_nonneg _)

/-- A matching has at most one edge at a vertex. For a set `F` of edges at
one vertex, the probability that the sampled matching uses an edge of `F` is
therefore at least `|F|/Δ`. -/
theorem le_mass_meets (hS : Sampled G D M p) {v : V} {F : Finset E}
    (hF : ∀ e ∈ F, G.Incident v e) :
    (F.card : ℝ) / D ≤ mass p (univ.filter fun i => ∃ e ∈ F, e ∈ M i) := by
  rw [← hS.expected_card F,mass,sum_filter]
  apply sum_le_sum
  intro i _
  split_ifs with h
  · have one : ((F.filter fun e => e ∈ M i).card : ℝ) ≤ 1 := by
      have le : (F.filter fun e => e ∈ M i).card ≤ 1 := card_le_one.mpr fun a ha b hb =>
        hS.matching i (mem_filter.mp ha).2 (mem_filter.mp hb).2 (hF a (mem_filter.mp ha).1)
          (hF b (mem_filter.mp hb).1)
      exact_mod_cast le
    calc p i * ((F.filter fun e => e ∈ M i).card : ℝ) ≤ p i * 1 :=
          mul_le_mul_of_nonneg_left one (hS.nonneg i)
      _ = p i := mul_one _
  · have empty : (F.filter fun e => e ∈ M i) = ∅ :=
      filter_eq_empty_iff.mpr fun e he hm => h ⟨e,he,hm⟩
    rw [empty,card_empty,Nat.cast_zero,mul_zero]

end Sampled

end Overfull.V64.Crossings
