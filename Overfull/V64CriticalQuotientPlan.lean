import Overfull.V64CriticalQuotientLayout
import Overfull.V64CriticalFactorSplice

/-! The quotient cycle cover, including the exact number of omitted
cycles at every expanded surviving vertex and coverage of all singletons. -/

namespace Overfull.V64.Multigraph

open Finset PetersenWeights OutsideAttachments CriticalPetersen
open scoped Classical

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
variable {G : Multigraph V E} {R : Multigraph PetersenVertex F} {d : ℕ} {z : PetersenVertex}
variable (Q : OutsideQuotient G (R := R) d univ z)

theorem OutsideQuotient.factor_plan (f : G.Feasible d) (obs : PetersenObstruction R d) :
    ∃ c : Row → ℕ, Fintype.card (Index c) = d ∧ ∃ C : Index c → Finset (G.SurvivingEdge Q.project),
      (∀ e, ∃ t, e ∈ C t) ∧ ∀ w, w ≠ z →
        let b (t : Index c) := G.selectedBoundary Q.project (C t) w
        (∀ t, (b t).card = 2 ∨ (b t).card = 0) ∧
        (w ∈ Q.singles → ∀ t, (b t).card = 2) ∧
        (w ∉ Q.singles → (univ.filter (fun t => (b t).card = 0)).card = d-(G.boundaryEdges (vertexFiber Q.project w)).card) := by
  let K := G.contract Q.project
  obtain ⟨L,away⟩ := Q.crossing_layout obs
  obtain ⟨c,total,weights⟩ := coefficients_of_nonfactorizable obs.2.2.1 obs.2.1 obs.1.2
    (fun h => obs.not_colorable ⟨h.choose,h.choose_spec.1⟩)
  let blocks (i : Fin 3) := decide (neighbor z i ∉ Q.singles)
  have wf (p : Slot) (keep : surviving z p) : L.weight p = 1+c (rows p).1+c (rows p).2 :=
    (L.weight_eq_multiplicity p).trans ((Q.pairs _ _ keep.1 keep.2).trans (weights p))
  obtain ⟨C,covers,degrees⟩ := cover_quotient_copies L z blocks c wf away
  refine ⟨c,(index_card c).trans total.symm,C,covers,?_⟩
  intro w ne b
  let omitted (t : Index c) := ∃ i : Fin 3, schedule z blocks c t = shortCycle i ∧ w = neighbor z i
  have when (t : Index c) : (b t).card = if omitted t then 0 else 2 := by
    have card := G.selectedBoundary_card Q.project (C t) w
    rw [degrees] at card
    simpa [omitted,ne] using card
  have omitted_block {t : Index c} (lost : omitted t) : w ∉ Q.singles := by
    obtain ⟨i,hi,rfl⟩ := lost
    have isBlock : blocks i = true := by
      cases t with
      | inl j => exact ((remainder_omits blocks j i).mp hi).1
      | inr j => exact ((row_omits z blocks j.1 i).mp hi).1
    simpa [blocks] using isBlock
  refine ⟨fun t => by by_cases h : omitted t <;> simp [when,h],fun hw t => by
    rw [when,ite_eq_right (fun k => omitted_block k hw)],?_⟩
  intro notSingle
  rw [Q.boundary_deficit f obs w ne]
  by_cases near : ∃ i, w = neighbor z i
  · obtain ⟨i,rfl⟩ := near
    have same : univ.filter (fun t => (b t).card = 0) =
        univ.filter (fun t => schedule z blocks c t = shortCycle i) := by
      ext t
      simp only [mem_filter,mem_univ,true_and,when]
      constructor
      · intro h
        have o : omitted t := by by_contra n; simp [n] at h
        obtain ⟨j,s,eq⟩ := o
        exact (neighbor_injective z eq) ▸ s
      · intro s
        exact ite_eq_left (show omitted t from ⟨i,s,rfl⟩)
    rw [same,omissions z blocks c i (by simpa [blocks] using notSingle),deleted_slot_weight R,weights]
  · have zero : R.multiplicity z w = 0 := Nat.eq_zero_of_not_pos
      (fun p => near ((neighbors_eq z w).mp ((obs.2.2.1 z w).mp p)))
    have all (t : Index c) : ¬ omitted t := fun ⟨i,_,h⟩ => near ⟨i,h⟩
    simp [when,all,zero]

end Overfull.V64.Multigraph
