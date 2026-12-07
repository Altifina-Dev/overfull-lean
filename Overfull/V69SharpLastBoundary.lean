import Overfull.V69SharpNineProjection
import Overfull.V69SharpPuncturedBoundary
import Overfull.V69SharpContractConnected

/-! If a vertex of the surviving clique misses every edge to an exterior
position, its position is the spoke mate of the deleted tip and only two
crossing copies survive. -/

namespace Overfull.V69.Sharp

open Finset Overfull.V64 Overfull.V64.Multigraph
open scoped Classical

variable {D : ℕ} (s : FiveStage D) (i : Fin 5)
local notation "Q" => partialGraph s i
local notation "B" => lastClique s i

theorem last_lifted : liftedShore (collapse s i) B = outerBlock s i := by
  ext u
  rw [mem_liftedShore,mem_vertexFiber,mem_vertexFiber]
  unfold collapse
  split <;> simp_all [toNine]

theorem last_boundary (large : 5 ≤ D) : ((Q).boundaryEdges B).card + (if i=0 then D-2 else 0) = D := by
  have p := boundary_project (punctured s) Q (collapse s i)
    (fun a b ne => by
      convert! (punctured s).edgesBetween_fibers (collapse s i) (a := a) (b := b) ne using 1
      congr 1
      apply Subsingleton.elim) B
  rw [last_lifted] at p
  rw [←p]
  exact outer_boundary s large i

set_option maxHeartbeats 180000 in
theorem last_per_vertex (u : B) : ((Q).edgesBetween {u.val} Bᶜ).card ≤ 1 := by
  have h := boundary_per_vertex Q B (D := D) (partial_feasible s i).1 u (last_regular s i u)
  convert! h using 3
  ext x
  simp

set_option maxHeartbeats 180000 in
theorem small_cut_of_no_survivor (large : 5 ≤ D) (v : B)
    (miss : ¬∃ e, (Q).Incident v.val e ∧ toNine s i ((Q).ends e).1 ≠ toNine s i ((Q).ends e).2) :
    ((Q).boundaryEdges B).card ≤ 2 := by
  have none : (Q).edgesBetween {v.val} Bᶜ = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    apply miss
    have inB := v.property
    change v.val ∈ vertexFiber (toNine s i) Option.none at inB
    rw [mem_vertexFiber] at inB
    rw [Multigraph.mem_edgesBetween] at he
    simp only [mem_singleton,mem_compl,lastClique,mem_vertexFiber] at he
    refine ⟨e,?_,?_⟩
    · rcases he with h|h
      · exact Or.inl h.1.symm
      · exact Or.inr h.2.symm
    · intro same
      rcases he with ⟨eq,h⟩|⟨h,eq⟩
      · exact h (same.symm.trans (eq ▸ inB))
      · exact h (same.trans (eq ▸ inB))
  have small := small_if_missed Q B (v := v) (by
    intro u
    convert! last_per_vertex s i u using 3
    ext x; simp) (by convert! none using 2; ext x; simp)
  have count := last_boundary s i large
  rw [last_size] at small
  split at count <;> omega

theorem exterior_survivor (large : 5 ≤ D) (odd : Odd D) (v : OtherPositions i) :
    ∃ e, (Q).Incident (.inr v) e ∧ toNine s i ((Q).ends e).1 ≠ toNine s i ((Q).ends e).2 := by
  classical
  have conn : (Q).Connected := by
    convert! connected_contract (punctured s) (collapse s i) (collapse_onto s i large) (punctured_connected s odd) using 1
  have size := partial_order s i
  have proper : ({Sum.inr v} : Finset (PartialVertex s i)) ≠ univ := by
    intro full
    have cards := congrArg card full
    simp only [card_singleton,card_univ] at cards
    change Fintype.card (PartialVertex s i) = _ at size
    omega
  obtain ⟨e,he⟩ := conn.2 {Sum.inr v} (singleton_nonempty _) proper
  have edges := ((Q).crosses_iff_ends {Sum.inr v} e).mp he
  simp only [mem_singleton] at edges
  refine ⟨e,?_,?_⟩
  · rcases edges.1 with h|h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · have unique (u : PartialVertex s i) : toNine s i u = some v ↔ u = Sum.inr v := by
      cases u <;> simp [toNine]
    have atV : toNine s i (.inr v) = some v := rfl
    intro same
    rcases edges.1 with h|h
    · exact edges.2 ⟨h,(unique _).mp (same.symm.trans (h ▸ atV))⟩
    · exact edges.2 ⟨(unique _).mp (same.trans (h ▸ atV)),h⟩

end Overfull.V69.Sharp
