import Overfull.V64CriticalLocalCover
import Overfull.V64CriticalCoverSplice
import Overfull.V64CriticalQuotientPlan
import Overfull.V64CriticalBlockSupply

/-! The d spanning two-factors covering every edge of a feasible critical
graph in Corollary 12.1(2). -/

namespace Overfull.V64.Multigraph

open Finset CriticalPetersen
open scoped Classical

variable {V E F : Type*} [Fintype V] [Fintype E] {G : Multigraph V E} {r d : ℕ}

theorem Critical.colorable_proper_shore (crit : G.Critical d) {B : Finset V} (proper : B ≠ univ) :
    (G.inducedOn B).Colorable d := by
  by_contra bad
  have nc : ¬ (G.onEdges (G.inducedEdges B)).Colorable d := by
    rintro ⟨col,h⟩
    apply bad
    exact ⟨col,fun {v e f} he hf same => @h v.val e f ((G.incident_inducedOn_iff v e).mp he)
      ((G.incident_inducedOn_iff v f).mp hf) same⟩
  have eq := crit.subgraph_eq_top G (show G.NoncolorableSubgraph d (B,G.inducedEdges B) from ⟨Subset.rfl,nc⟩)
  exact proper (congrArg Prod.fst eq)

theorem Critical.twoFactor_cover_feasible (crit : G.Critical d) (classification : G.GeneralStructure d)
    (f : G.Feasible d) (cap : G.MultiplicityLE r) (rp : 0 < r) (large : 6*r < d) (size : G.order*r ≤ 5*d) :
    ∃ T : Fin d → Finset E, (∀ t, G.SpanningTwoFactor (T t)) ∧ ∀ e, ∃ t, e ∈ T t := by
  obtain ⟨X,fam⟩ := classification.1
  obtain ⟨S,hs⟩ := G.exists_minimalObstruction crit.2.2.1
  obtain rfl : (univ,univ) = S := (crit.subgraph_eq_top G hs.1).symm
  have desc := (classification.2 X fam _).mp hs
  obtain ⟨b,R,z,obs,contraction⟩ := desc.2.2.2.2
  obtain ⟨Q,_,blocks⟩ := contraction.outsideQuotient_with_blocks G (fun i => (fam.1 i).2)
  obtain ⟨c,number,C,covered,plan⟩ := Q.factor_plan f obs
  let B := vertexFiber Q.project
  apply G.splice_factor_cover Q.project d number C covered
  intro w
  let crossing (t : Index c) := G.selectedBoundary Q.project (C t) w
  by_cases wz : w = z
  · have empty : B w = ∅ := by simpa [B,wz] using Q.outside
    refine ⟨fun _ => ∅,fun e => ?_,fun _ v => ?_⟩
    · exact (notMem_empty _ ((Finset.ext_iff.mp empty _).mp (G.mem_inducedEdges.mp e.property).1)).elim
    · exact (notMem_empty _ ((Finset.ext_iff.mp empty _).mp v.property)).elim
  have proper : B w ≠ univ := by
    obtain ⟨w',neq,away⟩ := (show ∀ w z : PetersenVertex, ∃ v, v ≠ w ∧ v ≠ z by decide) w z
    obtain ⟨v,hv⟩ := card_pos.mp (Q.tight w' away).1.pos
    intro eq
    have mem : v ∈ B w := eq ▸ mem_univ _
    exact neq ((mem_vertexFiber.mp hv).symm.trans (mem_vertexFiber.mp mem))
  have tight := Q.tight w wz
  obtain ⟨P⟩ := G.exists_boundaryPairing _ f tight (crit.colorable_proper_shore proper)
  obtain ⟨shape,singles,blanks⟩ := plan w wz
  by_cases small : w ∈ Q.singles
  · obtain ⟨v,only⟩ := Q.single _ small
    refine ⟨fun t => P.visitedClasses (crossing t),fun e => ?_,
      fun t a => P.visitedClasses_degree tight _ (singles small t) a⟩
    obtain ⟨l,r⟩ := G.mem_inducedEdges.mp e.property
    have a := mem_singleton.mp ((Finset.ext_iff.mp only _).mp l)
    have b' := mem_singleton.mp ((Finset.ext_iff.mp only _).mp r)
    exact (G.loopless e.val (a.trans b'.symm)).elim
  · refine P.local_cover tight crossing ?_ shape ((blanks small).trans P.unused_card.symm) ?_
    · intro a
      obtain ⟨t,hit⟩ := covered ((G.fiberBoundaryEquiv Q.project w) a).val
      exact ⟨t,mem_filter.mpr ⟨mem_univ _,hit⟩⟩
    · intro j _
      obtain ⟨i,eq⟩ := (blocks w wz).resolve_left small
      have general (A : Finset V) (eqA : A = X i) (p : G.BoundaryPairing A d) :
          ∃ T, p.insideClass j ⊆ T ∧ (G.inducedOn A).SpanningTwoFactor T := by
        subst A
        exact crit.block_local_factor classification fam f cap rp large size i p j
      exact general _ eq P

end Overfull.V64.Multigraph

namespace Overfull.V64

/-- The uniform large-order statement for the d-factor cover in Corollary 12.1(2). -/
theorem critical_feasible_factor_cover (edmonds : EdmondsMatchingPolytopeTheorem) (eight : PlantholtEight)
    (nine : PlantholtTipnisNine) (ten : PlantholtTipnisTen) (c : ℝ) (cp : 0 < c) (c1 : c < 1) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (r d : ℕ),
      0 < r → n₀ ≤ G.order → G.Critical d → G.MultiplicityLE r → G.Feasible d →
      (r:ℝ)*G.order ≤ (5-c)*d →
      ∃ T : Fin d → Finset E, (∀ t, G.SpanningTwoFactor (T t)) ∧ ∀ e, ∃ t, e ∈ T t := by
  obtain ⟨N,_,classify⟩ := general_structure_of_edmonds edmonds eight nine ten c cp c1
  refine ⟨max N 35,by omega,?_⟩
  intro V E _ _ G r d rp big crit cap f dense
  have size : G.order*r ≤ 5*d := by
    have bound : (G.order:ℝ)*r ≤ 5*d := by nlinarith only [dense,mul_nonneg cp.le (Nat.cast_nonneg d)]
    exact_mod_cast bound
  have high : 6*r < d := by
    have le := Nat.mul_le_mul_right r (show 35 ≤ G.order by omega)
    omega
  exact crit.twoFactor_cover_feasible (classify rp (by omega : N ≤ G.order) (by omega) f cap crit.2.2.1 dense)
    f cap rp high size

end Overfull.V64
