import Overfull.V64SmallShoreDeficiency
import Overfull.V64SplitBundles
import Overfull.V64PairPaths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-! Pairing the actual missing incidences of the old graph, with at most
one singleton in a component and at most t singletons in total. -/

namespace Overfull.V64.Multigraph

open Finset SimpleGraph
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E)

local notation "CType" => G.bundleSupport.ConnectedComponent
local notation "componentOf" => G.bundleSupport.connectedComponentMk

noncomputable def componentDeficit (D : ℕ) (c : CType) : ℕ :=
  ∑ v ∈ vertexFiber componentOf c, (D-G.degree v)

theorem odd_component_deficit {D : ℕ} (h : G.Feasible D) (c : CType)
    (odd : Odd (G.componentDeficit D c)) : D ≤ G.componentDeficit D c := by
  classical
  let X := vertexFiber componentOf c
  have emptyCut : G.boundaryEdges X = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    have adj : G.bundleSupport.Adj (G.ends e).1 (G.ends e).2 := (G.edge_mem_bundleSupport _).2
      ⟨e,G.mem_bundle_iff.mpr rfl⟩
    have same := ConnectedComponent.connectedComponentMk_eq_of_adj adj
    have impossible := (G.crosses_iff_ends X e).1 (mem_filter.mp he).2
    simp [X, mem_vertexFiber,same] at impossible
  have handshake := G.sum_degree_shore X
  rw [emptyCut,card_empty,Nat.add_zero] at handshake
  have total : G.componentDeficit D c + 2*G.inducedEdgeCount X = D*X.card := by
    rw [← handshake]
    change (∑ v ∈ X, (D-G.degree v)) + _ = _
    rw [←sum_add_distrib]
    simp [Nat.sub_add_cancel (h.1 _),Nat.mul_comm]
  have sizeOdd : Odd X.card := by
    by_contra hn
    obtain ⟨a,ha⟩ := (Nat.not_odd_iff_even.mp hn)
    obtain ⟨b,hb⟩ := odd
    rw [ha,Nat.mul_add,hb] at total
    omega
  have positive : 0 < X.card := Nat.pos_of_ne_zero (fun eq => by simp [eq] at sizeOdd)
  have ofeas := h.2 X sizeOdd
  have distribute : D*(X.card-1)+D = D*X.card := by
    rw [←Nat.mul_succ,Nat.succ_eq_add_one, Nat.sub_one_add_one positive.ne']
  omega

theorem singleton_component_bound {D t : ℕ} (pos : 0 < D) (h : G.Feasible D)
    (defBound : G.deficiency D ≤ t*D) :
    (univ.filter (fun c : CType => Odd (G.componentDeficit D c))).card ≤ t := by
  classical
  let S := univ.filter (fun c : CType => Odd (G.componentDeficit D c))
  have all : G.deficiency D = ∑ c, G.componentDeficit D c := by
    unfold componentDeficit deficiency
    rw [sum_vertexFibers]
    simp [liftedShore]
  have part : ∑ c ∈ S, G.componentDeficit D c ≤ ∑ c, G.componentDeficit D c :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
  have totals : S.card*D ≤ ∑ c ∈ S, G.componentDeficit D c := by
    simpa using sum_le_sum (s := S) (fun c hc => G.odd_component_deficit h c (mem_filter.mp hc).2)
  exact Nat.le_of_mul_le_mul_right (totals.trans (part.trans (all ▸ defBound))) pos

/-- All deficiency copies at vertices of a fixed old component. -/
abbrev MissingIn (D : ℕ) (c : CType) := (v : c) × Fin (D-G.degree v.val)

theorem missingIn_card (D : ℕ) (c : CType) :
    Fintype.card (G.MissingIn D c) = G.componentDeficit D c := by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,componentDeficit]
  exact (Finset.sum_subtype _ (fun v => by exact mem_vertexFiber)
    (fun v => D - G.degree v)).symm

/-- The bijection assigns every labeled deficiency copy to a singleton or
to precisely one end of a pair. The connecting paths use distinct edges. -/
theorem pair_missing_in_component (D : ℕ) (c : CType) :
    let m := G.componentDeficit D c
    ∃ (π : (Fin (m%2) ⊕ Fin (m/2) × Bool) ≃ G.MissingIn D c)
      (w : ∀ k : Fin (m/2), c.toSimpleGraph.Walk
        (π (.inr (k,false))).1 (π (.inr (k,true))).1),
      (∀ k, (w k).IsPath) ∧ ∀ ⦃i j⦄, i ≠ j → ∀ e ∈ (w i).edges, e ∉ (w j).edges := by
  intro m
  let statement (a : ℕ) := ∃ (π : (Fin (a%2) ⊕ Fin (a/2) × Bool) ≃ G.MissingIn D c)
      (w : ∀ k : Fin (a/2), c.toSimpleGraph.Walk
        (π (.inr (k,false))).1 (π (.inr (k,true))).1),
      (∀ k, (w k).IsPath) ∧ ∀ ⦃i j⦄, i ≠ j → ∀ e ∈ (w i).edges, e ∉ (w j).edges
  change statement (G.componentDeficit D c)
  rw [← G.missingIn_card D c]
  exact PairPaths.pair_component c.toSimpleGraph (fun z : G.MissingIn D c => z.1)
    c.connected_toSimpleGraph

end Overfull.V64.Multigraph
