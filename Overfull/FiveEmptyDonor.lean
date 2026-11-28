import Overfull.FivePhysicalIso
import Overfull.FiveZeroDonor

/-! Applying the physical zero-target donor test when the uniformly
augmented system has an empty auxiliary type. -/

namespace Overfull.BoundaryCrossing

open Finset SimpleGraph FiveCorners FiveActual ContractCircuit
open scoped Classical

variable {V T I : Type} [IsEmpty T]
  (J : SimpleGraph V) (lab : V→L) (pin : T→Bool→L) (d : ℕ)

theorem empty_donor
    (test : ∀ {R : Finset (graph J lab).edgeSet} (_ex : Exceptional (system J lab) R)
      (cs : I→Circuit (system J lab)),
      (∀ e : (graph J lab).edgeSet,e∈R ∨ ∃ i,e∈(cs i).edges) →
      (∀ i j e,e∈(cs i).edges → e∈(cs j).edges → i=j) →
      (∀ i,Disjoint R.val (cs i).edges) →
      ∃ i,HasDecomposition (system J lab) (R.val+(cs i).edges))
    {F : Finset (BoundaryAugment.AuxEdge (graph J lab).edgeSet T d)}
    (X : Exceptional (BoundaryAugment.system (system J lab) pin d) F)
    (cs : I→Circuit (BoundaryAugment.system (system J lab) pin d))
    (cover : ∀ e,e∈F ∨ ∃ i,e∈(cs i).edges)
    (unique : ∀ i j e,e∈(cs i).edges → e∈(cs j).edges → i=j)
    (dis : ∀ i,Disjoint F.val (cs i).edges) :
    ∃ i,HasDecomposition (BoundaryAugment.system (system J lab) pin d) (F.val+(cs i).edges) := by
  classical
  let A := system J lab
  let iso := FivePhysicalIso.noAux A T pin d
  let R := F.map iso.edge.toEmbedding
  let sc (i : I) := iso.circuit (cs i)
  have mm {e} {i : I} : iso.edge e∈(sc i).edges ↔ e∈(cs i).edges := by
    change iso.edge e∈(cs i).edges.map iso.edge ↔ _
    simp
  have rr (e) : iso.edge e∈R ↔ e∈F := by simp [R]
  have whole (e : (graph J lab).edgeSet) : e∈R ∨ ∃ i,e∈(sc i).edges := by
    obtain ⟨e,rfl⟩ := iso.edge.surjective e
    rcases cover e with h|⟨i,hi⟩
    · exact Or.inl ((rr e).mpr h)
    · exact Or.inr ⟨i,mm.mpr hi⟩
  have dist (i j : I) (e) (h : e∈(sc i).edges) (k : e∈(sc j).edges) : i=j := by
    obtain ⟨e,rfl⟩ := iso.edge.surjective e
    exact unique i j _ (mm.mp h) (mm.mp k)
  have sep (i : I) : Disjoint R.val (sc i).edges := by
    apply Multiset.disjoint_left.mpr
    intro e h k
    obtain ⟨e,rfl⟩ := iso.edge.surjective e
    exact Multiset.disjoint_left.mp (dis i) ((rr e).mp h) (mm.mp k)
  obtain ⟨i,h⟩ := test (FivePhysicalIso.exceptional iso F X) sc whole dist sep
  have out := iso.symm.decomp h
  refine ⟨i,?_⟩
  change HasDecomposition _ (((F.val.map iso.edge)+(cs i).edges.map iso.edge).map iso.edge.symm) at out
  simpa [Multiset.map_add,Multiset.map_map,Function.comp_def] using out

end Overfull.BoundaryCrossing
