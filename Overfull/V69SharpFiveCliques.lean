import Overfull.V69SharpFiveProperties

/-! The five-clique example of Theorem 10.1(3), with each of the five
four-block contractions specified by its equivalence relation. -/

namespace Overfull.V69.Sharp

open Finset Overfull.V64 Overfull.V64.Multigraph SharpExpansion
open scoped Classical

structure PuncturedFamily (D q : ℕ) where
  T : FiniteGraph
  blocks : Fin 5 → Finset T.Vertex
  order_eq : T.graph.order = 5*q-1
  connected : T.graph.Connected
  max_degree : T.graph.maxDegree = D
  feasible : T.graph.Feasible D
  simple : T.graph.MultiplicityLE 1
  index_eq : T.graph.chromaticIndex = D+1
  cliques : ∀ i, (blocks i).card = q-1 ∧ T.graph.Tight D (blocks i) ∧
    ∀ x ∈ blocks i, ∀ y ∈ blocks i, x ≠ y → T.graph.multiplicity x y = 1
  disjoint : ∀ i j, i ≠ j → Disjoint (blocks i) (blocks j)
  exhaustive : ∀ X, T.graph.Tight D X → X.card = 1 ∨ X = univ ∨ ∃ i, X = blocks i

noncomputable def fiveFamily {D : ℕ} (large : 5 ≤ D) (odd : Odd D) (s : FiveStage D) :
    PuncturedFamily D (evenOrder D 1 (by decide)) := by
  let T : FiniteGraph := ⟨alive s,s.T.graph.inducedEdges (alive s),punctured s⟩
  have q := evenOrder_simple odd
  refine ⟨T,outerBlock s,?_,punctured_connected s odd,(punctured_degree_index s odd).1,
    punctured_feasible s,punctured_simple s,(punctured_degree_index s odd).2,?_,?_,punctured_cases s large⟩
  · have sz := alive_order s
    change (punctured s).order = _
    omega
  · intro i
    exact ⟨(outer_full s i).1.trans (by omega),(outer_full s i).2,
      tight_clique _ (outer_full s i).1 (outer_full s i).2 (punctured_simple s)⟩
  · intro i j ne
    apply disjoint_left.mpr
    intro v hi hj
    have a : s.project v.val = (false,i) := (mem_vertexFiber (π := fun u : alive s => s.project u.val)).mp hi
    have b : s.project v.val = (false,j) := (mem_vertexFiber (π := fun u : alive s => s.project u.val)).mp hj
    exact ne (congrArg Prod.snd (a.symm.trans b))

theorem five_clique_contractions {D : ℕ} (large : 5 ≤ D) (odd : Odd D) :
    let q := evenOrder D 1 (by decide)
    ∃ S : PuncturedFamily D q, ∀ i : Fin 5, ∃ (W : Type) (_ : Fintype W) (π : S.T.Vertex → W),
      Function.Surjective π ∧ (∀ u v, π u = π v ↔ u = v ∨
        ∃ j, j ≠ i ∧ u ∈ S.blocks j ∧ v ∈ S.blocks j) ∧
      (S.T.graph.contract π).order = q+7 ∧ ¬ (S.T.graph.contract π).Colorable D := by
  let s := (five_stage large odd).some
  refine ⟨fiveFamily large odd s,fun i => ⟨PartialVertex s i,inferInstance,collapse s i,
    collapse_onto s i large,collapse_identifies s i,?_,partial_bad s large odd i⟩⟩
  change (partialGraph s i).order = _
  rw [partial_order,evenOrder_simple odd]

end Overfull.V69.Sharp
