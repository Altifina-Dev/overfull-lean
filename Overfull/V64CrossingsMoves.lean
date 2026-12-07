import Overfull.V64CrossingsSelection

/-! The consequences of moving the named vertices (TeX lines 2253–2271).
Each vertex named in the final list `ℬ` is moved to its specified label.
The probability of using an edge with both ends in `W` is at most
`r·C(|W|,2)/Δ`. A stopping sample that uses no such edge has no crossing
edge incident with `W` in the final assignment, so samples of total
probability at least `0.49β` have this property. A vertex outside `W` gains
at most `480000r` crossing edges, and its final crossing degree is at most
`δΔ` once `10001a ≤ δ/2` and `480000r ≤ δΔ/2`. -/

namespace Overfull.V64.Crossings

open Finset
open scoped Classical

variable {V E L ι : Type*}

/-- "Move each vertex named in `ℬ` to its specified label" (line 2253): the
final assignment. -/
noncomputable def moved (lab : V → L) (ℬ : Finset (V × L)) (v : V) : L :=
  if h : ∃ j, (v,j) ∈ ℬ then h.choose else lab v

theorem moved_of_mem {lab : V → L} {ℬ : Finset (V × L)}
    (uniq : ∀ u j j', (u,j) ∈ ℬ → (u,j') ∈ ℬ → j = j') {u : V} {j : L} (h : (u,j) ∈ ℬ) :
    moved lab ℬ u = j := by
  have ex : ∃ j, (u,j) ∈ ℬ := ⟨j,h⟩
  unfold moved
  rw [dite_eq_left ex]
  exact uniq u _ _ ex.choose_spec h

theorem moved_of_not {lab : V → L} {ℬ : Finset (V × L)} {v : V} (h : ∀ j, (v,j) ∉ ℬ) :
    moved lab ℬ v = lab v := by
  have no : ¬ ∃ j, (v,j) ∈ ℬ := fun ⟨j,hj⟩ => h j hj
  unfold moved
  rw [dite_eq_right no]

/-- A vertex whose label changes is named in `ℬ`. -/
theorem named_of_moved_ne {lab : V → L} {ℬ : Finset (V × L)} {v : V}
    (h : moved lab ℬ v ≠ lab v) : ∃ j, (v,j) ∈ ℬ := by
  by_contra no
  exact h (moved_of_not fun j hj => no ⟨j,hj⟩)

/-- At most `r` edges join two vertices, so at most `r·C(|W|,2)` edges have
both ends in `W`. -/
theorem card_inducedEdges_le [Fintype E] (G : Multigraph V E) {r : ℕ}
    (hr : G.MultiplicityLE r) (W : Finset V) :
    (G.inducedEdges W).card ≤ r * W.card.choose 2 := by
  have h := G.twice_inducedEdgeCount_le hr W
  have two : 2 * W.card.choose 2 = W.card * (W.card - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self _)
  have e : r * W.card * (W.card - 1) = 2 * (r * W.card.choose 2) := by
    rw [Nat.mul_assoc,← two]
    ring
  rw [e] at h
  unfold Multigraph.inducedEdgeCount at h
  omega

/-- "Among the stopping samples, exclude those using an edge with both ends
in `W`. The excluded probability is at most `r·C(|W|,2)/Δ`" (lines
2253–2255). -/
theorem Sampled.mass_inside_le [Fintype E] [Fintype ι] {G : Multigraph V E} {D : ℕ}
    {M : ι → Finset E} {p : ι → ℝ} (hS : Sampled G D M p) {r : ℕ} (hr : G.MultiplicityLE r)
    (W : Finset V) :
    mass p (univ.filter fun i => ∃ e ∈ G.inducedEdges W, e ∈ M i) ≤
      (r : ℝ) * (W.card.choose 2 : ℝ) / D := by
  have c : ((G.inducedEdges W).card : ℝ) ≤ (r : ℝ) * (W.card.choose 2 : ℝ) := by
    exact_mod_cast card_inducedEdges_le G hr W
  exact (hS.mass_meets_le _).trans (div_le_div_of_nonneg_right c hS.cast_pos.le)

/-- "At each moved vertex the sampled edge now ends at its own label, because
its other end stayed in place. At each stationary vertex of `W` the sampled
edge was internal and neither end moved" (lines 2256–2259). Here `N` is a
matching that contains `ℬ`, records no other pair at `W`, and uses no edge
with both ends in `W`. -/
theorem no_crossing_at_W [Fintype V] [Fintype L] {G : Multigraph V E} {lab : V → L}
    {U₁ W : Finset V} {ℬ : Finset (V × L)} {N : Finset E} (hN : G.IsMatching N)
    (uniq : ∀ u j j', (u,j) ∈ ℬ → (u,j') ∈ ℬ → j = j') (named : ∀ z ∈ ℬ, z.1 ∈ W)
    (WU : W ⊆ U₁) (subB : ℬ ⊆ recorded G lab U₁ N)
    (only : ∀ z ∈ recorded G lab U₁ N, z.1 ∈ W → z ∈ ℬ)
    (noInside : ∀ e ∈ N, ¬ ((G.ends e).1 ∈ W ∧ (G.ends e).2 ∈ W)) {e : E} (he : e ∈ N)
    (cross : Crossing G (moved lab ℬ) e) : (G.ends e).1 ∉ W ∧ (G.ends e).2 ∉ W := by
  have key : ∀ u, G.Incident u e → u ∉ W := by
    intro u inc uW
    have vW : otherEnd G e u ∉ W := by
      intro hv
      apply noInside e he
      rcases ends_eq_of_incident G inc with eq | eq <;> rw [eq]
      · exact ⟨uW,hv⟩
      · exact ⟨hv,uW⟩
    have vfix : moved lab ℬ (otherEnd G e u) = lab (otherEnd G e u) :=
      moved_of_not fun j hj => vW (named _ hj)
    have ne := (crossing_iff_otherEnd G (moved lab ℬ) inc).mp cross
    rw [vfix] at ne
    by_cases isNamed : ∃ j, (u,j) ∈ ℬ
    · obtain ⟨j,hj⟩ := isNamed
      obtain ⟨_,f,hf,incf,_,lf⟩ := mem_recorded.mp (subB hj)
      have ef : f = e := hN hf he incf inc
      rw [ef] at lf
      rw [moved_of_mem uniq hj] at ne
      exact ne lf.symm
    · have fix : moved lab ℬ u = lab u := moved_of_not fun j hj => isNamed ⟨j,hj⟩
      rw [fix] at ne
      have isRec : (u,lab (otherEnd G e u)) ∈ recorded G lab U₁ N :=
        mem_recorded.mpr ⟨WU uW,e,he,inc,ne,rfl⟩
      exact isNamed ⟨_,only _ isRec uW⟩
  exact ⟨key _ (Or.inl rfl),key _ (Or.inr rfl)⟩

/-- The samples with no crossing edge incident with `W` in the assignment
`lab'` (line 2260). -/
noncomputable def clearSamples [Fintype ι] (G : Multigraph V E) (lab' : V → L) (W : Finset V)
    (M : ι → Finset E) : Finset ι :=
  univ.filter fun i => ∀ e ∈ M i, Crossing G lab' e → (G.ends e).1 ∉ W ∧ (G.ends e).2 ∉ W

theorem mem_clearSamples [Fintype ι] {G : Multigraph V E} {lab' : V → L} {W : Finset V}
    {M : ι → Finset E} {i : ι} :
    i ∈ clearSamples G lab' W M ↔
      ∀ e ∈ M i, Crossing G lab' e → (G.ends e).1 ∉ W ∧ (G.ends e).2 ∉ W := by
  rw [clearSamples,mem_filter]
  exact and_iff_right (mem_univ i)

/-- The crossing edges at `v` in the final assignment are crossing edges of
the initial assignment or lead to a named vertex. -/
theorem crossingAt_moved_subset [Fintype E] (G : Multigraph V E) (lab : V → L)
    (ℬ : Finset (V × L)) {v : V} (hv : ∀ j, (v,j) ∉ ℬ) :
    crossingAt G (moved lab ℬ) v ⊆
      crossingAt G lab v ∪ (ℬ.image Prod.fst).biUnion fun u => G.parallelEdges v u := by
  intro e he
  obtain ⟨inc,cross⟩ := mem_crossingAt.mp he
  have ne := (crossing_iff_otherEnd G (moved lab ℬ) inc).mp cross
  rw [moved_of_not hv] at ne
  by_cases same : moved lab ℬ (otherEnd G e v) = lab (otherEnd G e v)
  · rw [same] at ne
    exact mem_union_left _ (mem_crossingAt.mpr ⟨inc,(crossing_iff_otherEnd G lab inc).mpr ne⟩)
  · obtain ⟨j,hj⟩ := named_of_moved_ne same
    refine mem_union_right _ (mem_biUnion.mpr ⟨otherEnd G e v,mem_image_of_mem Prod.fst hj,?_⟩)
    simp only [Multigraph.parallelEdges,mem_filter,mem_univ,true_and]
    exact ends_eq_of_incident G inc

/-- "A vertex outside `W` gains at most `480000r` crossing edges from the
move" (lines 2261–2262): each new crossing edge leads to one of the vertices
named in `ℬ`, and at most `r` edges lead to each of them. -/
theorem crossingDegree_moved_le [Fintype E] (G : Multigraph V E) {r : ℕ}
    (hr : G.MultiplicityLE r) (lab : V → L) (ℬ : Finset (V × L)) {v : V}
    (hv : ∀ j, (v,j) ∉ ℬ) :
    crossingDegree G (moved lab ℬ) v ≤ crossingDegree G lab v + ℬ.card * r := by
  have links : ((ℬ.image Prod.fst).biUnion fun u => G.parallelEdges v u).card ≤ ℬ.card * r := by
    calc ((ℬ.image Prod.fst).biUnion fun u => G.parallelEdges v u).card
        ≤ ∑ u ∈ ℬ.image Prod.fst, (G.parallelEdges v u).card := card_biUnion_le
      _ ≤ (ℬ.image Prod.fst).card • r := sum_le_card_nsmul _ _ _ fun u _ => hr v u
      _ ≤ ℬ.card * r := by
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right r card_image_le
  exact (card_le_card (crossingAt_moved_subset G lab ℬ hv)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left links _))

section

variable [Fintype V] [Fintype E] [Fintype L] [Fintype ι] {G : Multigraph V E} {lab : V → L}
  {U₁ : Finset V} {D : ℕ} {M : ι → Finset E} {p : ι → ℝ} {ℬ : Finset (V × L)}

/-- "Thus samples of total probability at least `β/2 − β/100 = 0.49β` have
no crossing edge incident with `W`" (lines 2259–2261), once
`r·C(|W|,2)/Δ ≤ β/100`. -/
theorem Selection.mass_clear_ge (h : Selection G lab U₁ D M p ℬ) (hS : Sampled G D M p)
    {r : ℕ} (hr : G.MultiplicityLE r)
    (hbig : (r : ℝ) * ((stageW G lab U₁ D M p ℬ).card.choose 2 : ℝ) / D ≤
      stageBeta G lab U₁ M p ℬ / 100) :
    49 / 100 * stageBeta G lab U₁ M p ℬ ≤
      mass p (clearSamples G (moved lab ℬ) (stageW G lab U₁ D M p ℬ) M) := by
  have sub : stopSamples G lab U₁ D M p ℬ \ (univ.filter fun i =>
      ∃ e ∈ G.inducedEdges (stageW G lab U₁ D M p ℬ), e ∈ M i) ⊆
      clearSamples G (moved lab ℬ) (stageW G lab U₁ D M p ℬ) M := by
    intro i hi
    obtain ⟨hstop,hin⟩ := mem_sdiff.mp hi
    obtain ⟨hstage,only⟩ := mem_filter.mp hstop
    have subB : ℬ ⊆ recorded G lab U₁ (M i) := (mem_filter.mp hstage).2
    have noInside : ∀ e ∈ M i, ¬ ((G.ends e).1 ∈ stageW G lab U₁ D M p ℬ ∧
        (G.ends e).2 ∈ stageW G lab U₁ D M p ℬ) := by
      intro e he both
      exact hin (mem_filter.mpr ⟨mem_univ _,e,G.mem_inducedEdges.mpr both,he⟩)
    refine mem_clearSamples.mpr fun e he cross => ?_
    exact no_crossing_at_W (hS.matching i) (fun _ _ _ a b => h.unique hS a b)
      (fun _ hz => h.named_mem_W hz) h.W_subset subB only noInside he cross
  have m1 := mass_sdiff_ge hS.nonneg (stopSamples G lab U₁ D M p ℬ) (univ.filter fun i =>
    ∃ e ∈ G.inducedEdges (stageW G lab U₁ D M p ℬ), e ∈ M i)
  have m2 := mass_mono hS.nonneg sub
  have m3 := hS.mass_inside_le hr (stageW G lab U₁ D M p ℬ)
  have m4 := h.stop
  linarith

/-- The final crossing degree outside `W` (lines 2261–2271). "Its initial
crossing degree was at most `δΔ/2` in `U₁`, at most `10001aΔ` in `U \ U₁`,
and at most `aΔ` outside `U`. Choose `a` so that `10001a ≤ δ/2`, and then
choose `Δ/r` so large that `480000r ≤ δΔ/2`. The final crossing degree
outside `W` is at most `max{δ/2,10001a,a}Δ + 480000r ≤ δΔ`." -/
theorem Selection.final_degree_le (h : Selection G lab U₁ D M p ℬ) {r : ℕ}
    (hr : G.MultiplicityLE r) {U : Finset V} {a : ℝ} (ha : 0 ≤ a)
    (hlight : ∀ u ∈ U \ U₁, (crossingDegree G lab u : ℝ) ≤ 10001 * a * D)
    (hout : ∀ v ∉ U, (crossingDegree G lab v : ℝ) ≤ a * D)
    (ha' : 10001 * a ≤ deltaOf (stageBeta G lab U₁ M p ℬ) / 2)
    (hr' : 480000 * (r : ℝ) ≤ deltaOf (stageBeta G lab U₁ M p ℬ) * D / 2) {v : V}
    (hv : v ∉ stageW G lab U₁ D M p ℬ) :
    (crossingDegree G (moved lab ℬ) v : ℝ) ≤ deltaOf (stageBeta G lab U₁ M p ℬ) * D := by
  have Dnn : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have init : (crossingDegree G lab v : ℝ) ≤ deltaOf (stageBeta G lab U₁ M p ℬ) * D / 2 := by
    by_cases v1 : v ∈ U₁
    · exact h.light v1 hv
    · have scale : 10001 * a * D ≤ deltaOf (stageBeta G lab U₁ M p ℬ) / 2 * D :=
        mul_le_mul_of_nonneg_right ha' Dnn
      by_cases vU : v ∈ U
      · have b := hlight v (mem_sdiff.mpr ⟨vU,v1⟩)
        linarith
      · have b := hout v vU
        have small : a * D ≤ 10001 * a * D := by
          have nn := mul_nonneg ha Dnn
          linarith
        linarith
  have notNamed : ∀ j, (v,j) ∉ ℬ := fun j hj => hv (h.named_mem_W hj)
  have gain : (crossingDegree G (moved lab ℬ) v : ℝ) ≤
      (crossingDegree G lab v : ℝ) + (ℬ.card : ℝ) * r := by
    exact_mod_cast crossingDegree_moved_le G hr lab ℬ notNamed
  have few : (ℬ.card : ℝ) * r ≤ 480000 * r := by
    have c : (ℬ.card : ℝ) ≤ 480000 := by exact_mod_cast h.card_le
    exact mul_le_mul_of_nonneg_right c (Nat.cast_nonneg r)
  linarith

end

end Overfull.V64.Crossings
