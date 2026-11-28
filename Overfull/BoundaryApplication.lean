import Overfull.BoundaryCuts
import Overfull.CriticalPalette
import Overfull.ResidualPalette
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Applying the boundary recoloring proposition to the graph formed by
removing the interiors and retaining all private leaves. -/

namespace Overfull

open Finset SimpleGraph

namespace BoundaryApplication

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A union of whole original parts and an arbitrary set of exceptional vertices. -/
def WholeParts {k : ℕ} (part : V → Option (Fin k)) (S : Finset V) : Prop :=
  ∀ i u v, part u = some i → part v = some i → (u ∈ S ↔ v ∈ S)

private theorem cut_pair {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (X : Finset W) (u v : W) :
    s(u,v) ∈ graphCutEdges H X ↔ H.Adj u v ∧ ¬(u ∈ X ↔ v ∈ X) := by
  simp only [graphCutEdges, mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.toFinset_mk_eq,
    Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_compl]
  tauto

theorem cut_compl {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (X : Finset W) : graphCutEdges H Xᶜ = graphCutEdges H X := by
  ext e
  induction e using Sym2.inductionOn with
  | _ a b =>
    simp only [cut_pair, mem_compl]
    tauto

theorem cut_after_deletion {d k : ℕ} (part : V → Option (Fin k)) {S : Finset V}
    (whole : WholeParts part S) :
    graphCutEdges (boundaryGraph G d part) (originalLift S) =
      graphCutEdges (deficiencyCompletion G d) (originalLift S) := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [cut_pair, cut_pair]
    cases x with
    | inr l => cases y <;> rfl
    | inl u =>
      cases y with
      | inr l => rfl
      | inl v =>
        change ((G.Adj u v ∧ ¬∃ i, part u = some i ∧ part v = some i) ∧ _) ↔ (G.Adj u v ∧ _)
        simp [originalLift]
        intro disjointSides _ i hu hv
        exact disjointSides (whole i u v hu hv)

/-- Odd cuts and all the vertex inequalities for even cuts, including at leaves.
Complementing the vertex set gives exactly the same cut. -/
theorem boundary_cut_conditions {d k : ℕ} (part : V → Option (Fin k))
    (hd : G.maxDegree ≤ d) (bound : NoOddOverfull G d) (S : Finset V) (whole : WholeParts part S) :
    let B := graphCutEdges (boundaryGraph G d part) (originalLift S)
    (Odd S.card → d ≤ B.card) ∧
    (Even S.card → ∀ v, 2 * (B.filter (fun e => v ∈ e)).card ≤ B.card) := by
  dsimp only
  rw [cut_after_deletion G part whole]
  refine ⟨completion_odd_cut_card G d hd bound S, ?_⟩
  rintro even (u | leaf)
  · exact completion_even_cut_card G d hd bound S even u
  · let H := deficiencyCompletion G d
    let B := graphCutEdges H (originalLift S)
    have sub : B.filter (fun e => Sum.inr leaf ∈ e) ⊆ H.incidenceFinset (.inr leaf) := by
      intro e he
      obtain ⟨he, hv⟩ := mem_filter.mp he
      exact SimpleGraph.mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp (mem_filter.mp he).1, hv⟩
    have small := card_le_card sub
    rw [H.card_incidenceFinset_eq_degree, deficiencyCompletion_degree_leaf] at small
    have cardEq := completion_cut_identity G d hd S
    rw [graphEdgeEnds_cutSize] at cardEq
    obtain ⟨t, ht⟩ := even
    have cardEven : Even ((B.card : ℕ) : ℤ) := by
      use (d : ℤ) * t - inducedEdgeCount G S
      change ((graphCutEdges H (originalLift S)).card : ℤ) = _
      dsimp [H]
      rw [cardEq, ht]
      push_cast
      ring
    have fits := card_filter_le B (fun e => Sum.inr leaf ∈ e)
    obtain ⟨z,hz⟩ := cardEven
    change 2 * (B.filter _).card ≤ B.card
    omega

theorem degree_sum_parity {d k : ℕ} (part : V → Option (Fin k)) (hd : G.maxDegree ≤ d)
    (S : Finset V) (whole : WholeParts part S) :
    (∑ v ∈ S, ((boundaryGraph G d part).degree (.inl v) : ℤ)) % 2 =
      ((d : ℤ) * S.card) % 2 := by
  let J := boundaryGraph G d part
  have h := Cuts.sum_degree (graphEdgeEnds J) (originalLift S)
  simp only [graphEdgeEnds_degree, graphEdgeEnds_cutSize] at h
  rw [cut_after_deletion G part whole] at h
  have hD := completion_cut_identity G d hd S
  rw [graphEdgeEnds_cutSize] at hD
  rw [hD] at h
  have reduced : (∑ v ∈ originalLift S, (J.degree v : ℤ)) % 2 = ((d : ℤ) * S.card) % 2 := by omega
  rw [originalLift, Finset.sum_map] at reduced
  exact reduced

omit [DecidableEq V] in
theorem leaf_count {d : ℕ} (hd : G.maxDegree ≤ d) :
    (Fintype.card (Σ v, Fin (d - G.degree v)) : ℤ) =
      (d : ℤ) * Fintype.card V - 2 * G.edgeFinset.card := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, Nat.cast_sum]
  simp_rw [Nat.cast_sub ((G.degree_le_maxDegree _).trans hd)]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
  push_cast
  ring

/-- Summing the degrees at original vertices counts every boundary edge. -/
theorem edge_count_le {d k : ℕ} (part : V → Option (Fin k)) :
    (boundaryGraph G d part).edgeFinset.card ≤ ∑ v : V, (boundaryGraph G d part).degree (.inl v) := by
  let J := boundaryGraph G d part
  have cover : J.edgeFinset ⊆ univ.biUnion (fun v : V => J.incidenceFinset (.inl v)) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have adj : J.Adj x y := SimpleGraph.mem_edgeFinset.mp he
      cases x with
      | inl u => exact mem_biUnion.mpr ⟨u, mem_univ _, SimpleGraph.mem_incidenceFinset.mpr
          ⟨SimpleGraph.mem_edgeFinset.mp he, Sym2.mem_mk_left _ _⟩⟩
      | inr l =>
        cases y with
        | inl v => exact mem_biUnion.mpr ⟨v, mem_univ _, SimpleGraph.mem_incidenceFinset.mpr
            ⟨SimpleGraph.mem_edgeFinset.mp he, Sym2.mem_mk_right _ _⟩⟩
        | inr l' => exact False.elim adj
  simpa [J.card_incidenceFinset_eq_degree] using
    (card_le_card cover).trans (card_biUnion_le)

theorem degree_in_part {d k : ℕ} (part : V → Option (Fin k)) (hd : G.maxDegree ≤ d)
    {u : V} {i : Fin k} (hu : part u = some i) :
    (boundaryGraph G d part).degree (.inl u) +
      (univ.filter (fun v => part v = some i ∧ G.Adj u v)).card = d := by
  have ext : (exteriorGraph G part).neighborFinset u =
      (G.neighborFinset u).filter (fun v => part v ≠ some i) := by
    ext v
    rw [(exteriorGraph G part).mem_neighborFinset, mem_filter, G.mem_neighborFinset]
    change (G.Adj u v ∧ ¬∃ j, part u = some j ∧ part v = some j) ↔ _
    simp [hu]
  have inside : univ.filter (fun v => part v = some i ∧ G.Adj u v) =
      (G.neighborFinset u).filter (fun v => part v = some i) := by
    ext v
    simp [SimpleGraph.mem_neighborFinset, and_comm]
  have split := card_filter_add_card_filter_not (s := G.neighborFinset u) (fun v => part v = some i)
  rw [← ext, SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at split
  rw [inside, attachPrivateLeaves_degree_original]
  have bound := (G.degree_le_maxDegree u).trans hd
  omega

/-- The hypotheses of the two-colour correction for the boundary graph in the
main application. A cut that contains the private-leaf part is represented
by its complement. The leaf parity target is the parity of the original order. -/
structure RepairInstance {n d k : ℕ} (α : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (part : Fin n → Option (Fin k)) : Prop where
  parts : 1 ≤ k ∧ k ≤ 4 ∧ ∀ i, ∃ v, part v = some i
  host_degree : G.maxDegree ≤ d
  order_bound : 2 * ((n - 1) / 8) ≤ d
  inside : ∀ i u, part u = some i →
    (1 - α) * d ≤ ((univ.filter (fun v => part v = some i ∧ G.Adj u v)).card : ℝ)
  exceptional_count : ((univ.filter (fun v => part v = none)).card : ℝ) ≤ α * d
  exceptional_degree : ∀ u, part u = none → (boundaryGraph G d part).degree (.inl u) = d
  other_degree : ∀ u, part u ≠ none → ((boundaryGraph G d part).degree (.inl u) : ℝ) ≤ α * d
  leaf_degree : ∀ l, ((boundaryGraph G d part).degree (.inr l) : ℝ) ≤ α * d
  edges : ((boundaryGraph G d part).edgeFinset.card : ℝ) ≤ α * d ^ 2
  degree_parity : ∀ S, WholeParts part S →
    (∑ v ∈ S, ((boundaryGraph G d part).degree (.inl v) : ℤ)) % 2 = ((d : ℤ) * S.card) % 2
  leaf_parity : (Fintype.card (Σ v, Fin (d - G.degree v)) : ℤ) % 2 = ((d : ℤ) * n) % 2
  cuts : ∀ S, WholeParts part S →
    let B := graphCutEdges (boundaryGraph G d part) (originalLift S)
    (Odd S.card → d ≤ B.card) ∧ (Even S.card → ∀ v, 2 * (B.filter (fun e => v ∈ e)).card ≤ B.card)
  initial : ∃ C : (boundaryGraph G d part).lineGraph.Coloring (Fin d), ∃ bad : Finset (Fin d),
    bad.card ≤ 2 ∧ (∀ v, part v = none → ∀ c, c ∉ missingAt C (.inl v)) ∧
    ∀ c ∉ bad, (∀ i, Even (univ.filter (fun v => part v = some i ∧ c ∈ missingAt C (.inl v))).card) ∧
      (univ.filter (fun l => c ∉ missingAt C (.inr l))).card % 2 = n % 2

/-- The unresolved recolouring assertion, restricted to the private-leaf
graphs to which Theorem 2.2 applies. -/
def CorrectTwoColors : Prop := by
  classical
  exact ∃ (α : ℝ) (d₀ : ℕ), 0 < α ∧ α < 1 ∧
    ∀ {n d k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (part : Fin n → Option (Fin k)),
    d₀ ≤ d → RepairInstance (d := d) α G part →
    ∃ C : (boundaryGraph G d part).lineGraph.Coloring (Fin d),
      ∀ i c, Even (univ.filter (fun v => part v = some i ∧ c ∈ missingAt C (.inl v))).card

theorem boundary_of_two_color_correction (repair : CorrectTwoColors) : BoundaryColoringTheorem := by
  classical
  obtain ⟨α, d₀, ha, ha', fixColors⟩ := repair
  obtain ⟨t, ht⟩ := exists_nat_gt (1 / α)
  refine ⟨α / 6, max (max d₀ 8) t, by positivity, by linarith, by omega, ?_⟩
  intro n d k G inst part hk₁ hk₂ nonempty hd thresholds noOdd small dense critical
  have d₀le : d₀ ≤ d := by omega
  have tle : t ≤ d := by omega
  have threshold : 2 * ((n - 1) / 8) ≤ d := by omega
  have nd : n ≤ 5 * d := by omega
  have one : 1 ≤ α * (d : ℝ) := by
    have h₁ := (div_lt_iff₀ ha).mp ht
    have h₂ : (t : ℝ) ≤ d := by exact_mod_cast tle
    nlinarith [mul_le_mul_of_nonneg_left h₂ ha.le]
  let U := univ.filter (fun v => part v = none)
  let J := boundaryGraph G d part
  have outside (v : Fin n) (hv : part v ≠ none) : (J.degree (.inl v) : ℝ) ≤ α / 6 * d := by
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hv
    have eq := degree_in_part G part hd hi
    have rr : (J.degree (.inl v) : ℝ) +
        (univ.filter (fun w => part w = some i ∧ G.Adj v w)).card = d := by exact_mod_cast eq
    linarith [dense i v hi]
  have scale : α / 6 * (d : ℝ) ≤ α * d := by nlinarith [mul_nonneg ha.le (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have total : (J.edgeFinset.card : ℝ) ≤ α * d ^ 2 := by
    have cover : (J.edgeFinset.card : ℝ) ≤ ∑ v : Fin n, (J.degree (.inl v) : ℝ) := by
      exact_mod_cast edge_count_le G (d := d) part
    have split := Finset.sum_filter_add_sum_filter_not (s := univ)
      (fun v : Fin n => part v = none) (fun v => (J.degree (.inl v) : ℝ))
    rw [← split] at cover
    have exc : ∑ v ∈ U, (J.degree (.inl v) : ℝ) = U.card * d := by
      calc
        _ = ∑ _v ∈ U, (d : ℝ) := Finset.sum_congr rfl (fun v hv => by
          rw [show J.degree (.inl v) = d from boundary_degree_exceptional G d hd part (mem_filter.mp hv).2])
        _ = _ := by simp
    have other := Finset.sum_le_sum (s := univ.filter (fun v : Fin n => part v ≠ none))
      (fun v hv => outside v (mem_filter.mp hv).2)
    simp only [Finset.sum_const, nsmul_eq_mul] at other
    have ns := card_filter_le univ (fun v : Fin n => part v ≠ none)
    simp only [card_univ, Fintype.card_fin] at ns
    have nr : ((univ.filter (fun v : Fin n => part v ≠ none)).card : ℝ) ≤ 5 * d := by
      exact_mod_cast ns.trans nd
    have hpos : 0 ≤ α / 6 * (d : ℝ) := by positivity
    have first : (U.card : ℝ) * d ≤ (α / 6 * d) * d := mul_le_mul_of_nonneg_right small (by positivity)
    rw [show ∑ v ∈ univ.filter (fun w : Fin n => part w = none), (J.degree (.inl v) : ℝ) = U.card * d from exc] at cover
    nlinarith [mul_le_mul_of_nonneg_right nr hpos]
  obtain ⟨i, x, y, hx, hy, hxy, ⟨f⟩⟩ := critical
  have initial := initial_boundary_part_parity hd part hx hy hxy f
  have leaves := leaf_count G hd
  simp only [Fintype.card_fin] at initial leaves
  obtain ⟨C,hC⟩ := fixColors G part d₀le
    { parts := ⟨hk₁,hk₂,nonempty⟩, host_degree := hd, order_bound := threshold,
      inside := fun i v hv => (by linarith [dense i v hv] : (1 - α) * d ≤ _),
      exceptional_count := small.trans scale, exceptional_degree := fun _ => boundary_degree_exceptional G d hd part,
      other_degree := fun v hv => (outside v hv).trans scale,
      leaf_degree := fun l => by rw [attachPrivateLeaves_degree_leaf]; simpa using one,
      edges := total, degree_parity := degree_sum_parity G part hd,
      leaf_parity := by omega, cuts := boundary_cut_conditions G part hd noOdd, initial := initial }
  exact ⟨C, by simpa [missingAt] using hC⟩

end BoundaryApplication
end Overfull
