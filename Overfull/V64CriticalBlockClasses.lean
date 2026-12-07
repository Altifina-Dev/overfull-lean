import Overfull.V64CriticalBlockFactor
import Overfull.V64BoundaryPairing

/-! The classes paired with crossing copies each miss just the unique
block endpoint of their copy. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype E] {G : Multigraph V E} {B : Finset V} {d : ℕ}

namespace BoundaryPairing

noncomputable def insideClass (P : G.BoundaryPairing B d) (i : Fin d) : Finset (G.inducedEdges B) :=
  univ.filter (fun e => P.inside e = i)

theorem inside_proper (P : G.BoundaryPairing B d) : (G.inducedOn B).Proper P.inside := by
  intro v e f he hf same
  have x := (G.incident_inducedOn_iff v e).mp he
  have y := (G.incident_inducedOn_iff v f).mp hf
  have eq := (P.interiorAgreement v e x).trans (same.trans (P.interiorAgreement v f y).symm)
  exact Subtype.ext (congrArg (fun t : G.incidentEdges v.val => t.val) ((P.palette v).injective eq))

theorem class_matching (P : G.BoundaryPairing B d) (i : Fin d) : (G.inducedOn B).IsMatching (P.insideClass i) := by
  intro v e f he hf ev fv
  exact P.inside_proper ev fv ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)

theorem class_misses_one (P : G.BoundaryPairing B d) (tight : G.Tight d B) (i : Fin d) :
    ∃ y : B, (G.inducedOn B).uncoveredBy (P.insideClass i) = {y} := by
  let H := G.inducedOn B
  have tightH : H.Tight d univ := by
    refine ⟨by simpa only [card_univ,Fintype.card_coe] using tight.1,?_⟩
    rw [H.inducedEdgeCount_univ,card_univ,Fintype.card_coe,Fintype.card_coe]
    exact tight.2
  have eq : H.uncoveredBy (P.insideClass i) = univ \ H.coveredVertices P.inside univ i := by
    ext v
    rw [H.mem_uncoveredBy,mem_sdiff]
    simp only [mem_univ,true_and]
    apply not_congr
    simp [insideClass,coveredVertices,H.mem_endVertices]
  apply card_eq_one.mp
  rw [eq]
  convert H.card_uncovered_of_tight P.inside_proper tightH i using 1
  congr 1
  ext v
  simp

theorem boundary_missed_iff (P : G.BoundaryPairing B d) (tight : G.Tight d B) (b : G.boundaryEdges B)
    (v : B) : v ∈ (G.inducedOn B).uncoveredBy (P.insideClass (P.boundary b)) ↔ G.Incident v.val b.val := by
  have miss (w : B) (h : G.Incident w.val b.val) : w ∈ (G.inducedOn B).uncoveredBy (P.insideClass (P.boundary b)) := by
    apply ((G.inducedOn B).mem_uncoveredBy _ _).mpr
    rintro ⟨e,he,hv⟩
    have old := (G.incident_inducedOn_iff w e).mp hv
    have eq := (P.interiorAgreement w e old).trans ((mem_filter.mp he).2.trans (P.boundaryAgreement w b h).symm)
    have same := congrArg Subtype.val ((P.palette w).injective eq)
    exact (mem_filter.mp b.property).2.2 (same ▸ e.property)
  obtain ⟨w,hw,inc⟩ := (mem_filter.mp b.property).2.1
  let a : B := ⟨w,hw⟩
  have wa := miss a inc
  obtain ⟨y,hy⟩ := P.class_misses_one tight (P.boundary b)
  refine ⟨fun h => ?_,miss v⟩
  have eq : v = a := (mem_singleton.mp (hy ▸ h)).trans (mem_singleton.mp (hy ▸ wa)).symm
  exact eq ▸ inc

end BoundaryPairing
end Overfull.V64.Multigraph
