import Overfull.V64CriticalBlockClasses
import Overfull.V64CriticalBlockInterior

/-! Block size, internal minimum support degree and local factors for every
class of a feasible critical graph in the density range. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {G : Multigraph V E} {r d : ℕ}

omit [Fintype V] in
theorem internal_support_degree {B : Finset V} (tight : G.Tight d B) (large : 5 ≤ B.card)
    (feasible : G.Feasible d) (irreducible : ∀ A ⊂ B, 3 ≤ A.card → ¬ G.Tight d A) (v : B) :
    2 ≤ (G.inducedOn B).bundleSupport.degree v := by
  let H := G.inducedOn B
  have another (u : B) (ne : u ≠ v) : ∃ w, H.bundleSupport.Adj v w ∧ w ≠ u := by
    obtain ⟨e,he,atV,notU⟩ := two_internal_neighbors tight large feasible irreducible v.property u.property
      (fun h => ne (Subtype.ext h.symm))
    let f : G.inducedEdges B := ⟨e,he⟩
    have vx : H.Incident v f := (G.incident_inducedOn_iff v f).mpr atV
    refine ⟨H.otherEnd v f,H.support_adj_of_joins (H.joins_otherEnd vx),?_⟩
    intro eq
    exact notU ((G.incident_inducedOn_iff u f).mp (eq ▸ H.otherEnd_incident v f))
  have card : 1 < Fintype.card B := by rw [Fintype.card_coe]; omega
  obtain ⟨u,ne⟩ := Fintype.exists_ne_of_one_lt_card card v
  obtain ⟨a,ha,_⟩ := another u ne
  obtain ⟨b,hb,ab⟩ := another a ha.ne.symm
  exact one_lt_card.mpr ⟨a,(H.bundleSupport.mem_neighborFinset ..).mpr ha,b,
    (H.bundleSupport.mem_neighborFinset ..).mpr hb,ab.symm⟩

theorem Critical.block_local_factor {X : Fin 4 → Finset V} (crit : G.Critical d) (classification : G.GeneralStructure d)
    (family : G.TightFamily d X) (feasible : G.Feasible d) (cap : G.MultiplicityLE r) (rp : 0 < r)
    (large : 6*r < d) (size : G.order*r ≤ 5*d) (i : Fin 4) (P : G.BoundaryPairing (X i) d)
    (j : Fin d) : ∃ F, P.insideClass j ⊆ F ∧ (G.inducedOn (X i)).SpanningTwoFactor F := by
  have lower (k : Fin 4) : d ≤ (X k).card*r :=
    (evenOrder_capacity d rp).trans ((Nat.mul_le_mul_left r (size_of_tight_family rp cap family k)).trans_eq (Nat.mul_comm ..))
  have fat : 5 ≤ (X i).card := by
    by_contra! h
    exact large.not_ge ((lower i).trans (Nat.mul_le_mul_right _ (by omega)))
  have tight := (family.1 i).2
  obtain ⟨s,hs⟩ := tight.1
  let h := s+1
  have n : (G.inducedOn (X i)).order+1 = 2*h := by
    change Fintype.card (X i)+1 = _
    rw [Fintype.card_coe]
    dsimp [h]
    omega
  have total := crit.family_card classification family
  have others := sum_le_sum (s := (univ : Finset (Fin 4)).erase i) (fun k _ => lower k)
  have ex := sum_erase_add (univ : Finset (Fin 4)) (fun k => (X k).card) (mem_univ i)
  have otherCount : ((univ : Finset (Fin 4)).erase i).card = 3 := by simp
  simp only [sum_const,otherCount,nsmul_eq_mul,← sum_mul] at others
  have room : (h+2)*r ≤ d := by
    dsimp [h]
    nlinarith only [size,others,congrArg (·*r) ex,congrArg (·*r) total,congrArg (·*r) hs]
  obtain ⟨y,one⟩ := P.class_misses_one tight j
  exact near_perfect_extends_to_twoFactor (P.class_matching j) one (G.cap_inducedOn cap _)
    (G.deficiency_inducedOn_of_tight feasible tight)
    (internal_support_degree tight fat feasible (fun _ a b => crit.no_proper_tight_block classification family i a b)) n large room

end Overfull.V64.Multigraph
