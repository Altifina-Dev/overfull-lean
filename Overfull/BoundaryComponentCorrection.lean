import Overfull.BoundarySwitchGraph
import Overfull.BoundaryPreparedClasses

/-! The original part parities from a colouring correct on switch components,
with the local moves constructed directly from the detached graph. -/

namespace Overfull.BoundaryStars

open Finset SimpleGraph PaletteBounds BoundaryParity BoundaryRecords KempeSelection
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj] {d : ℕ}

/-- Restore all original part parities in the proper colouring of the
large-link detachment. The single assumption on the input colouring is the
target on each combined switch component. -/
theorem restore_component_targets (f : J.lineGraph.Coloring (Fin d)) (part : V → Option (Fin 5)) (U : Finset V)
    (ex : ∀ v, part v=none ↔ v∈U) {α : ℝ} (positive : 0<d) (ha : 0≤α) (one : 1≤α*d)
    (small : (U.card:ℝ)≤α*d) (full : ∀ v∈U, J.degree v=d) (ordinary : ∀ v∉U, (J.degree v:ℝ)≤α*d)
    (priv : HasPrivateLarge J d part α) (target : Fin 5 → Bit)
    (degrees : ∀ i, ((∑ v∈univ.filter (fun v => part v=some i), J.degree v:ℕ):Bit) = d*target i)
    (correct : let G := switchGraph U (linkWeight J d part) α
      ∀ (q : G.ConnectedComponent) (c : Fin d),
        (covered f (Function.Embedding.refl V) (univ.filter (fun v => ∃ i, part v=some i ∧ G.connectedComponentMk i=q)) c:Bit) =
        ∑ i∈univ.filter (fun i => G.connectedComponentMk i=q), target i) :
    ∃ g : J.lineGraph.Coloring (Fin d), ∀ i c,
      (covered g (Function.Embedding.refl V) (univ.filter fun v => part v=some i) c:Bit)=target i := by
  classical
  let G := switchGraph U (linkWeight J d part) α
  have existsRep (q : G.ConnectedComponent) : ∃ i, G.connectedComponentMk i=q := by
    induction q using Quot.ind with
    | _ i => exact ⟨i,rfl⟩
  choose rep ok using existsRep
  let root (i : Fin 5) := rep (G.connectedComponentMk i)
  let P (i : Fin 5) := univ.filter (fun v => part v=some i)
  have lift (i) : G.connectedComponentMk (root i)=G.connectedComponentMk i := ok _
  have fixed (i) : root (root i)=root i := congrArg rep (lift i)
  have paths (i) : G.Reachable i (root i) := ConnectedComponent.exact (lift i).symm
  apply fix_coloring P (fun i j ne => disjoint_left.mpr (fun v vi vj =>
    ne (Option.some.inj ((mem_filter.mp vi).2.symm.trans (mem_filter.mp vj).2)))) target G root fixed paths
    (fun g {_ _} ij {_ _} ab => graph_switch g part U ex positive ha one small full ordinary priv target ij ab) f degrees
  intro j c
  by_cases rootJ : root j=j
  · have iff (i) : root i=j ↔ G.connectedComponentMk i=G.connectedComponentMk j := by
      constructor
      · intro h
        exact (lift i).symm.trans (congrArg G.connectedComponentMk h)
      · intro h
        exact (congrArg rep h).trans rootJ
    have labels : univ.filter (fun i => root i=j)=univ.filter (fun i => G.connectedComponentMk i=G.connectedComponentMk j) := by
      ext i
      simp only [mem_filter,mem_univ,true_and,iff i]
    rw [labels]
    have union : (univ.filter (fun i => G.connectedComponentMk i=G.connectedComponentMk j)).biUnion P =
        univ.filter (fun v => ∃ i, part v=some i ∧ G.connectedComponentMk i=G.connectedComponentMk j) := by
      ext v
      simp [P,and_comm]
    rw [union]
    exact correct _ c
  · have empty : univ.filter (fun i => root i=j)=∅ := eq_empty_iff_forall_notMem.mpr (fun i h =>
      rootJ ((mem_filter.mp h).2 ▸ fixed i))
    rw [empty]
    simp [covered]

end Overfull.BoundaryStars
