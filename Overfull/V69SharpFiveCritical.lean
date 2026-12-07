import Overfull.V69SharpFiveCliques
import Overfull.V69SharpLastBoundary
import Overfull.V69SharpEvenClique
import Overfull.V69SharpTinyCut

/-! Theorem 10.1(3). Every proper induced subgraph of each of the five
four-clique contractions admits a Δ-coloring. The only external results
used for this assertion are the cited order-eight and order-nine theorems. -/

namespace Overfull.V69.Sharp

open Finset Overfull.V64 Overfull.V64.Multigraph SharpExpansion
open scoped Classical

variable {D : ℕ} (s : FiveStage D) (i : Fin 5)
local notation "Q" => partialGraph s i
local notation "B" => lastClique s i

theorem deletion_colored (eight : PlantholtEight) (nine : PlantholtTipnisNine)
    (large : 5 ≤ D) (odd : Odd D) (v : PartialVertex s i) : ((Q).vertexDeletion v).Colorable D := by
  classical
  by_cases incident : ∃ e, (Q).Incident v e ∧ toNine s i ((Q).ends e).1 ≠ toNine s i ((Q).ends e).2
  · obtain ⟨e,hit,cross⟩ := incident
    exact deletion_from_incident Q e v hit (crossing_deletion nine Q (toNine s i) (nine_order i)
      (partial_feasible s i) (nine_tight s i odd) (nine_interiors s i) e cross)
  · rcases v with v|v
    · have inner := left_mem_clique s i v
      let z : PartialVertex s i := .inl v
      have few := small_cut_of_no_survivor s i large ⟨z,inner⟩ incident
      apply tiny_cut_deletion Q B z (partial_feasible s i).1 few
      · intro w
        convert! last_per_vertex s i w using 3
        ext x; simp
      · let labels : Fintype ((punctured s).SurvivingEdge (collapse s i)) := inferInstance
        let _ : DecidableEq (PartialVertex s i) := fun _ _ => Classical.propDecidable _
        let _ : Fintype ((punctured s).SurvivingEdge (collapse s i)) := labels
        apply eight D _ _ _ _ ((Q).feasible_inducedOn (partial_feasible s i) _)
        rw [Fintype.card_coe,card_compl,last_size]
        have sz := partial_order s i
        change Fintype.card (PartialVertex s i) = D+8 at sz
        omega
      · let labels : Fintype ((punctured s).SurvivingEdge (collapse s i)) := inferInstance
        let _ : DecidableEq (PartialVertex s i) := fun _ _ => Classical.propDecidable _
        let _ : Fintype ((punctured s).SurvivingEdge (collapse s i)) := labels
        obtain ⟨m,hm⟩ := odd
        let k := m-1
        have size : Fintype.card ((B).erase z) = 2*k+2 := by
          rw [Fintype.card_coe,card_erase_of_mem inner,last_size]
          dsimp [k]
          omega
        have index : D-2 = 2*k+1 := by dsimp [k]; omega
        rw [index]
        apply even_simple_palette _ size
        intro u w
        rw [(Q).multiplicity_inducedOn]
        by_cases eq : u.val=w.val
        · simp [eq,Multigraph.multiplicity_self]
        · exact (last_full s i ⟨u.val,(mem_erase.mp u.property).2⟩ ⟨w.val,(mem_erase.mp w.property).2⟩
            (fun h => eq (congrArg (fun x : B => x.val) h))).le
    · exact (incident (exterior_survivor s i large odd v)).elim

private theorem color_induced_fintype {V E : Type} (G : Multigraph V E) (a b : Fintype E)
    (X : Finset V) {D : ℕ} (h : (@Multigraph.inducedOn V E G a X).Colorable D) :
    (@Multigraph.inducedOn V E G b X).Colorable D := by
  cases Subsingleton.elim a b
  exact h

theorem five_cliques (eight : PlantholtEight) (nine : PlantholtTipnisNine)
    (D : ℕ) (large : 5 ≤ D) (odd : Odd D) :
    let q := evenOrder D 1 (by decide)
    ∃ S : PuncturedFamily D q, ∀ i : Fin 5, ∃ (W : Type) (_ : Fintype W) (π : S.T.Vertex → W),
      Function.Surjective π ∧ (∀ u v, π u = π v ↔ u = v ∨
        ∃ j, j ≠ i ∧ u ∈ S.blocks j ∧ v ∈ S.blocks j) ∧
      (S.T.graph.contract π).order = q+7 ∧ ¬ (S.T.graph.contract π).Colorable D ∧
      ∀ X : Finset W, X ≠ univ → ((S.T.graph.contract π).inducedOn X).Colorable D := by
  let s := (five_stage large odd).some
  refine ⟨fiveFamily large odd s,fun i => ⟨PartialVertex s i,inferInstance,collapse s i,
    collapse_onto s i large,collapse_identifies s i,?_,partial_bad s large odd i,?_⟩⟩
  · change (partialGraph s i).order = _
    rw [partial_order,evenOrder_simple odd]
  · intro X small
    have all := proper_shores_from_deletions (partialGraph s i) (deletion_colored s i eight nine large odd) small
    exact color_induced_fintype (partialGraph s i) _ _ X all

end Overfull.V69.Sharp
