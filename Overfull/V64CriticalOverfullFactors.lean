import Overfull.V64CriticalDeletionClasses

/-! The just-overfull case of Corollary 12.1(2), with a prescribed edge
on the spanning two-factor. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E)

def PartitionsComplement {k : ℕ} (F : Finset E) (M : Fin k → Finset E) : Prop :=
  (∀ i, G.IsMatching (M i)) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
  (∀ i, Disjoint F (M i)) ∧ ∀ e, e ∈ F ∨ ∃ i, e ∈ M i

omit [Fintype V] in
/-- Turn the other Δ−2 color classes into an indexed partition of the complement. -/
theorem partition_from_deletion (e : E) {d : ℕ}
    (c : ((univ : Finset E).erase e) → Fin d) (hc : (G.onEdges (univ.erase e)).Proper c)
    (a b : Fin d) (ab : a ≠ b) :
    let F := insert e (deletionClass e c a ∪ deletionClass e c b)
    ∃ (M : Fin (d-2) → Finset E) (index : Fin (d-2) ≃ ((univ.erase a).erase b)),
      G.PartitionsComplement F M ∧ ∀ i, M i = deletionClass e c (index i).val := by
  let I := ((univ.erase a).erase b)
  have size : I.card = d-2 := by
    rw [show I = (univ.erase a).erase b from rfl,card_erase_of_mem (by simp [ab.symm]),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  let idx : Fin (d-2) ≃ I := Fintype.equivOfCardEq (by simp [size])
  let M (i : Fin (d-2)) := deletionClass e c (idx i).val
  refine ⟨M,idx,⟨fun i => G.deletionClass_matching e hc _,?_,?_,?_⟩,fun _ => rfl⟩
  · intro i j ne
    exact deletionClass_disjoint e c (fun h => ne (idx.injective (Subtype.ext h)))
  · intro i
    apply disjoint_left.mpr
    intro f hf hm
    have inI := (idx i).property
    obtain ⟨nb,tail⟩ := mem_erase.mp inI
    have na := (mem_erase.mp tail).1
    rcases mem_insert.mp hf with eq | both
    · exact deleted_not_mem_class e c _ ((congrArg (fun x => x ∈ M i) eq).mp hm)
    · rcases mem_union.mp both with ha | hb
      · exact disjoint_left.mp (deletionClass_disjoint e c na) hm ha
      · exact disjoint_left.mp (deletionClass_disjoint e c nb) hm hb
  · intro f
    by_cases fe : f = e
    · exact Or.inl (mem_insert.mpr (Or.inl fe))
    let g : (univ : Finset E).erase e := ⟨f,mem_erase.mpr ⟨fe,mem_univ _⟩⟩
    have hits : f ∈ deletionClass e c (c g) := (mem_deletionClass e).mpr ⟨g.property,rfl⟩
    by_cases fa : c g = a
    · exact Or.inl (mem_insert_of_mem (mem_union_left _ (fa ▸ hits)))
    by_cases fb : c g = b
    · exact Or.inl (mem_insert_of_mem (mem_union_right _ (fb ▸ hits)))
    let z : I := ⟨c g,mem_erase.mpr ⟨fb,mem_erase.mpr ⟨fa,mem_univ _⟩⟩⟩
    exact Or.inr ⟨idx.symm z,by simpa only [M,Equiv.apply_symm_apply] using hits⟩

theorem Critical.missing_at_endpoint {d : ℕ} (crit : G.Critical d) (e : E)
    {c : ((univ : Finset E).erase e) → Fin d} (hc : (G.onEdges (univ.erase e)).Proper c)
    {v : V} (inc : G.Incident v e) : ∃ a : Fin d, v ∈ G.uncoveredBy (deletionClass e c a) := by
  have count := G.card_missing_classes e hc v
  have lost := G.deletion_degree_at e inc
  have deg := (G.degree_le_maxDegree v).trans_eq crit.2.1
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (univ.filter fun i => v ∈ G.uncoveredBy (deletionClass e c i)).card)
  exact ⟨a,(mem_filter.mp ha).2⟩

/-- No degree threshold is needed in the just-overfull case. -/
theorem Critical.prescribed_twoFactor_just_overfull {d : ℕ} (crit : G.Critical d)
    (odd : Odd G.order) (size : Fintype.card E = d*(G.order/2)+1) (e : E) :
    ∃ (F : Finset E) (M : Fin (d-2) → Finset E), e ∈ F ∧ G.TwoFactorWithOneOddCycle F ∧
      G.PartitionsComplement F M ∧ ∀ i, (G.uncoveredBy (M i)).card = 1 := by
  let J := G.onEdges (univ.erase e)
  obtain ⟨c,hc⟩ := crit.2.2.2 e
  have tight : J.Tight d univ := by
    refine ⟨by simpa only [card_univ,order] using odd,?_⟩
    rw [J.inducedEdgeCount_univ,Fintype.card_coe,card_erase_of_mem (mem_univ _),card_univ,card_univ,size]
    obtain ⟨k,hk⟩ := odd
    change 2*(d*(G.order/2)+1-1) = d*(G.order-1)
    rw [show G.order/2 = k by omega,show G.order-1 = 2*k by omega]
    simp [Nat.mul_left_comm]
  have near (i : Fin d) : (G.uncoveredBy (deletionClass e c i)).card = 1 := by
    rw [G.uncovered_deletionClass]
    exact J.card_uncovered_of_tight hc tight i
  obtain ⟨a,ha⟩ := crit.missing_at_endpoint G e hc (v := (G.ends e).1) (Or.inl rfl)
  obtain ⟨b,hb⟩ := crit.missing_at_endpoint G e hc (v := (G.ends e).2) (Or.inr rfl)
  have ab : a ≠ b := fun eq => (G.disjoint_missing_at_ends e hc crit.2.2.1 a ha) (eq ▸ hb)
  have one (i : Fin d) {x : V} (h : x ∈ G.uncoveredBy (deletionClass e c i)) :
      G.uncoveredBy (deletionClass e c i) = {x} := by
    obtain ⟨y,hy⟩ := card_eq_one.mp (near i)
    exact hy.trans (congrArg singleton (mem_singleton.mp (hy ▸ h)).symm)
  obtain ⟨M,idx,partition,classes⟩ := G.partition_from_deletion e c hc a b ab
  refine ⟨_,M,mem_insert_self ..,G.twoFactor_of_almost_perfect e
    (G.deletionClass_matching e hc a) (G.deletionClass_matching e hc b)
    (deletionClass_disjoint e c ab) (deleted_not_mem_class e c a) (deleted_not_mem_class e c b)
    (one a ha) (one b hb),partition,?_⟩
  intro i
  rw [classes]
  exact near _

end Overfull.V64.Multigraph
