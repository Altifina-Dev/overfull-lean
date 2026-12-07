import Overfull.V64Multigraph
import Overfull.V60FiniteGraphs

/-! The two v64 cutoffs for the multigraph obtained by taking the same
positive number of copies of every edge of a finite simple graph. -/

namespace Overfull.V64

open Finset SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The first coordinate identifies the support edge. The second distinguishes
its parallel copies. -/
noncomputable def uniformCopies (r : ℕ) : Multigraph V (G.edgeSet × Fin r) where
  ends e := e.1.val.out
  loopless e := by
    have adj : G.Adj e.1.val.out.1 e.1.val.out.2 := by
      change s(e.1.val.out.1, e.1.val.out.2) ∈ G.edgeSet
      have projected : s(e.1.val.out.1, e.1.val.out.2) = e.1.val := e.1.val.out_eq
      rw [projected]
      exact e.1.property
    exact adj.ne

private theorem incident_iff {r : ℕ} (v : V) (e : G.edgeSet × Fin r) :
    (uniformCopies G r).Incident v e ↔ v ∈ e.1.val := by
  change (v = e.1.val.out.1 ∨ v = e.1.val.out.2) ↔ v ∈ e.1.val
  exact Sym2.mem_iff.symm.trans (congrArg (fun p : Sym2 V => v ∈ p) e.1.val.out_eq).to_iff

/-- Each layer receives its own copy of the palette of the support graph. -/
theorem uniformCopies_colorable {r d : ℕ} (h : G.lineGraph.Colorable d) :
    (uniformCopies G r).Colorable (r * d) := by
  classical
  obtain ⟨color⟩ := h
  let number : (Fin r × Fin d) ≃ Fin (r * d) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun e => number (e.2, color e.1), ?_⟩
  intro v e f he hf same
  have pair := number.injective same
  refine Prod.ext ?_ (congrArg Prod.fst pair)
  by_contra distinct
  exact color.valid (lineGraph_adj_iff_exists.mpr
    ⟨distinct, v, (incident_iff G v e).mp he, (incident_iff G v f).mp hf⟩)
    (congrArg Prod.snd pair)

section Counting

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

private theorem count_copies (r : ℕ) (S : Finset (Sym2 V))
    (edges : ∀ p ∈ S, p ∈ G.edgeSet) :
    ((univ : Finset (G.edgeSet × Fin r)).filter fun e => e.1.val ∈ S).card =
      r * S.card := by
  classical
  let T := (univ : Finset (G.edgeSet × Fin r)).filter fun e => e.1.val ∈ S
  let eqv : ↥T ≃ Fin r × ↥S :=
    { toFun := fun e => (e.val.2, ⟨e.val.1.val, (mem_filter.mp e.property).2⟩)
      invFun := fun p => ⟨(⟨p.2.val, edges _ p.2.property⟩, p.1),
        mem_filter.mpr ⟨mem_univ _, p.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, T] using
    Fintype.card_congr eqv

theorem uniformCopies_degree (r : ℕ) (v : V) :
    (uniformCopies G r).degree v = r * G.degree v := by
  classical
  have edges : (uniformCopies G r).incidentEdges v =
      (univ.filter fun e : G.edgeSet × Fin r => e.1.val ∈ G.incidenceFinset v) := by
    ext e
    rw [Multigraph.mem_incidentEdges, incident_iff, mem_filter, mem_incidenceFinset]
    change (v ∈ e.1.val) ↔ (_ ∧ e.1.val ∈ G.edgeSet ∧ v ∈ e.1.val)
    simp [e.1.property]
  rw [Multigraph.degree, edges, count_copies G r _ (fun p hp =>
    (mem_incidenceFinset.mp hp).1), G.card_incidenceFinset_eq_degree]

theorem uniformCopies_maxDegree [Nonempty V] (r : ℕ) :
    (uniformCopies G r).maxDegree = r * G.maxDegree := by
  apply le_antisymm
  · apply Finset.sup_le
    intro v _
    rw [uniformCopies_degree]
    exact Nat.mul_le_mul_left r (G.degree_le_maxDegree v)
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    rw [hv, ← uniformCopies_degree]
    exact (uniformCopies G r).degree_le_maxDegree v

omit [DecidableEq V] in
theorem uniformCopies_multiplicityLE (r : ℕ) : (uniformCopies G r).MultiplicityLE r := by
  classical
  intro u v
  let S := (uniformCopies G r).parallelEdges u v
  have unique (e : S) : e.val.1.val = s(u,v) := by
    have h := (mem_filter.mp e.property).2
    change e.val.1.val.out = (u, v) ∨ e.val.1.val.out = (v, u) at h
    calc
      e.val.1.val = s(e.val.1.val.out.1, e.val.1.val.out.2) := e.val.1.val.out_eq.symm
      _ = s(u,v) := by
        rcases h with h | h
        · rw [h]
        · rw [h]
          exact Sym2.eq_swap
  have inj : Function.Injective (fun e : S => e.val.2) := by
    intro e f same
    exact Subtype.ext (Prod.ext (Subtype.ext ((unique e).trans (unique f).symm)) same)
  simpa only [Multigraph.multiplicity, Fintype.card_coe, Fintype.card_fin, S] using
    Fintype.card_le_of_injective _ inj

theorem uniformCopies_inducedEdgeCount (r : ℕ) (X : Finset V) :
    (uniformCopies G r).inducedEdgeCount X = r * Overfull.inducedEdgeCount G X := by
  classical
  let S := G.edgeFinset.filter fun p => p.toFinset ⊆ X
  have edges : (uniformCopies G r).inducedEdges X =
      (univ.filter fun e : G.edgeSet × Fin r => e.1.val ∈ S) := by
    ext e
    rw [Multigraph.mem_inducedEdges]
    simp only [S, mem_filter, mem_univ, true_and, mem_edgeFinset, e.1.property]
    change (e.1.val.out.1 ∈ X ∧ e.1.val.out.2 ∈ X) ↔ e.1.val.toFinset ⊆ X
    have pair : e.1.val.toFinset = {e.1.val.out.1, e.1.val.out.2} := by
      calc
        _ = s(e.1.val.out.1, e.1.val.out.2).toFinset :=
          congrArg Sym2.toFinset e.1.val.out_eq.symm
        _ = _ := Sym2.toFinset_mk_eq
    rw [pair, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  have size : S.card = Overfull.inducedEdgeCount G X := by
    rw [Overfull.inducedEdgeCount, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
    exact G.card_filter_edgeFinset_toFinset_subset X
  rw [Multigraph.inducedEdgeCount, edges, count_copies G r S
    (fun p hp => mem_edgeFinset.mp (mem_filter.mp hp).1), size]

private theorem noOddOverfull_support {r d : ℕ} (hr : 0 < r)
    (h : (uniformCopies G r).NoOverfull (r * d)) : Overfull.NoOddOverfull G d := by
  intro X odd
  have bound := h X odd
  rw [uniformCopies_inducedEdgeCount] at bound
  have scaled : r * (2 * Overfull.inducedEdgeCount G X) ≤ r * (d * (X.card - 1)) := by
    simpa only [Nat.mul_left_comm 2 r, Nat.mul_assoc] using bound
  have unscaled := Nat.le_of_mul_le_mul_left scaled hr
  obtain ⟨k, hk⟩ := odd
  have half : X.card - 1 = 2 * (X.card / 2) := by omega
  rw [half, Nat.mul_left_comm d 2] at unscaled
  omega

end Counting

/-- The v64 general cutoff for any positive uniform edge multiplicity. -/
theorem uniformCopies_general :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ), 0 < r →
      n₀ ≤ Fintype.card V →
      r * (2 * ((Fintype.card V - 1) / 8) - 1) < (uniformCopies G r).maxDegree →
      ((uniformCopies G r).chromaticIndex = (uniformCopies G r).maxDegree ↔
        (uniformCopies G r).NoOverfull (uniformCopies G r).maxDegree) := by
  obtain ⟨n₀, positive, main⟩ := Overfull.v60_general_finite
  refine ⟨n₀, positive, ?_⟩
  intro V _ _ G _ r hr large threshold
  let _ : Nonempty V := Fintype.card_pos_iff.mp (positive.trans_le large)
  rw [uniformCopies_maxDegree] at threshold
  have raw := (Nat.mul_lt_mul_left hr).mp threshold
  have supportThreshold : 2 * ((Fintype.card V - 1) / 8) ≤ G.maxDegree := by omega
  rw [(uniformCopies G r).chromaticIndex_eq_maxDegree_iff, uniformCopies_maxDegree]
  refine ⟨(uniformCopies G r).noOverfull_of_colorable, fun no => ?_⟩
  apply uniformCopies_colorable
  apply (Overfull.chromaticIndex_eq_maxDegree_iff G).mp
  exact (main G large supportThreshold).mpr
    ((Overfull.noOverfull_iff_noOddOverfull G _ le_rfl).mpr (noOddOverfull_support G hr no))

/-- The v64 regular cutoff for any positive uniform edge multiplicity. -/
theorem uniformCopies_regular :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (r d : ℕ), 0 < r →
      n₀ ≤ Fintype.card V → G.IsRegularOfDegree d →
      r * (2 * (Fintype.card V / 10) - 1) < r * d →
      ((uniformCopies G r).OneFactorization (r * d) ↔
        (uniformCopies G r).NoOverfull (r * d)) := by
  obtain ⟨n₀, positive, main⟩ := Overfull.v60_regular_finite
  refine ⟨n₀, positive, ?_⟩
  intro V _ _ G _ r d hr large reg threshold
  have raw := (Nat.mul_lt_mul_left hr).mp threshold
  have supportThreshold : 2 * (Fintype.card V / 10) ≤ d := by omega
  have regular : (uniformCopies G r).Regular (r * d) := fun v => by
    rw [uniformCopies_degree, reg.degree_eq]
  rw [← (uniformCopies G r).colorable_iff_oneFactorization_of_regular regular]
  refine ⟨(uniformCopies G r).noOverfull_of_colorable, fun no => ?_⟩
  apply uniformCopies_colorable
  apply (Overfull.oneFactorization_iff_colorable_of_regular G reg).mp
  exact (main G d large reg supportThreshold).mpr (noOddOverfull_support G hr no)

end Overfull.V64
