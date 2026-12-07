import Overfull.V64GeneralClassTwoCritical
import Overfull.V64AttachmentBoundsMarked

/-! The exact 4Δ−h count outside the four interiors and the bound
1 ≤ h ≤ 3r−1 for two distinct critical subgraphs in Proposition 11.6. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {G : Overfull.V64.Multigraph V E}

noncomputable def commonCriticalEdges (D : ℕ) : Finset E :=
  univ.filter (fun e => ∀ S, G.MinimalObstruction D S → e ∈ S.2)

theorem mem_commonCriticalEdges {D : ℕ} (e : E) :
    e ∈ G.commonCriticalEdges D ↔ (G.onEdges (univ.erase e)).Colorable D := by
  simp only [commonCriticalEdges,mem_filter,mem_univ,true_and,colorable_erase_iff_every_minimal]

omit [Fintype V] in
theorem described_edges_outside_interiors {D : ℕ} {X : Fin 4 → Finset V} (family : G.TightFamily D X)
    {S : Finset V × Finset E} (desc : G.DescribedObstruction D X S) :
    S.2.card = (interiorCopies (G := G) X).card+4*D := by
  let B := univ.biUnion X
  have count := card_sdiff_add_card_eq_card desc.2.2.1
  rw [desc.2.2.2.1] at count
  have shore := desc.2.1.2
  rw [← count,show 5+B.card-1 = B.card+4 by omega,Nat.mul_add,Nat.mul_comm D B.card] at shore
  have interior := G.interiorCopies_identity family
  change 2*(interiorCopies (G := G) X).card+4*D = B.card*D at interior
  rw [desc.1]
  change G.inducedEdgeCount S.1 = _
  omega

theorem two_shore_common_count {D r : ℕ} (hr : 0 < r) (large : 70*r < D)
    (feasible : G.Feasible D) (cap : G.MultiplicityLE r) {X : Fin 4 → Finset V}
    (family : G.TightFamily D X) {C : Finset V} (four : C.card = 4) (dis : Disjoint (univ.biUnion X) C)
    (u v : V) (ne : u ≠ v) (uT : u ∉ univ.biUnion X ∪ C) (vT : v ∉ univ.biUnion X ∪ C)
    (du : G.DescribedObstruction D X (insert u (univ.biUnion X ∪ C),G.inducedEdges (insert u (univ.biUnion X ∪ C))))
    (dv : G.DescribedObstruction D X (insert v (univ.biUnion X ∪ C),G.inducedEdges (insert v (univ.biUnion X ∪ C))))
    (crit : G.MinimalObstruction D (insert u (univ.biUnion X ∪ C),G.inducedEdges (insert u (univ.biUnion X ∪ C)))) :
    let T := univ.biUnion X ∪ C
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ 3*r-1 ∧ h = (G.edgesBetween T {u}).card ∧
      (G.inducedEdges T \ interiorCopies (G := G) X).card + h = 4*D := by
  classical
  intro T
  let B := univ.biUnion X
  have Ucard := described_edges_outside_interiors family du
  have Vcard := described_edges_outside_interiors family dv
  change G.inducedEdgeCount (insert u T) = _ at Ucard
  change G.inducedEdgeCount (insert v T) = _ at Vcard
  rw [inserted_edges_eq T uT] at Ucard
  rw [inserted_edges_eq T vT] at Vcard
  have common : (G.edgesBetween T {u}).card = (G.edgesBetween T {v}).card := by omega
  have positive := critical_tip_positive T uT crit
  let h := (G.edgesBetween T {u}).card
  have rough : h ≤ 14*r := by
    have low := (nine_shore_counts feasible.1 cap family dv).1
    have uu : ({u} : Finset V) ⊆ (insert v T)ᶜ := singleton_subset_iff.mpr
      (mem_compl.mpr (fun hit => (mem_insert.mp hit).elim ne uT))
    have bU := (card_le_card (G.edgesBetween_mono_right B uu)).trans low
    have cU := G.singleton_edgesBetween_le (U := C) (x := u) (fun hit => uT (mem_union_right _ hit)) cap
    rw [four] at cU
    have uB : Disjoint ({u} : Finset V) B := by simpa using (fun hit => uT (mem_union_left _ hit) : u ∉ B)
    have parts := card_edgesBetween_union_right (G := G) uB dis
    rw [G.edgesBetween_comm {u} B] at parts
    change (G.edgesBetween T {u}).card ≤ _
    rw [G.edgesBetween_comm T {u},parts]
    omega
  obtain ⟨b,R,z,obs,quotient⟩ := du.2.2.2.2
  obtain ⟨data,marks⟩ := quotient.outsideQuotient_with_singletons G (fun i => (family.1 i).2)
  have old : u ∈ insert u T \ univ.biUnion X := mem_sdiff.mpr ⟨mem_insert_self ..,fun hb => uT (mem_union_left _ hb)⟩
  obtain ⟨a,ha,single⟩ := marks u old
  have az : a ≠ z := fun eq => data.away (eq ▸ ha)
  have row := data.singleton_missing uT obs.2.1 az single
  change R.multiplicity z a+h = D at row
  have room : r ≤ R.multiplicity z a := by omega
  have bound := data.reserve_singleton obs hr (by omega) feasible.1 cap
    (v := v) (by simpa [ne.symm] using vT) uT ha single room
  change (G.edgesBetween T {v}).card + r ≤ 4*r-1 at bound
  have contained : interiorCopies (G := G) X ⊆ G.inducedEdges T := by
    intro e he
    obtain ⟨u,v⟩ := G.mem_inducedEdges.mp (interiorCopies_subset X he)
    exact G.mem_inducedEdges.mpr ⟨mem_union_left _ u,mem_union_left _ v⟩
  have remainder := card_sdiff_add_card_eq_card contained
  refine ⟨h,positive,?_,rfl,?_⟩
  · change (G.edgesBetween T {u}).card ≤ _
    omega
  · change (G.inducedEdges T \ interiorCopies (G := G) X).card+(G.edgesBetween T {u}).card = _
    change (G.inducedEdges T).card + _ = _ at Ucard
    omega

end Overfull.V64.Multigraph
