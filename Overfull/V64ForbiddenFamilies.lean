import Overfull.V64ForbiddenStage
import Overfull.V64SharpDeletionCounts
import Overfull.V64ForbiddenColoring
import Mathlib.Analysis.SpecificLimits.Basic

/-! The two simple sharpness constructions of Theorem 12.4, at every
positive clone multiplicity m. -/

namespace Overfull.V64.ForbiddenExamples

open Finset SharpExpansion Multigraph
open scoped Classical

structure Example (T : FiniteGraph) (n d p : ℕ) (r : ℕ := 1) : Prop where
  order_eq : T.graph.order = n
  connected : T.graph.Connected
  cap : T.graph.MultiplicityLE r
  feasible : T.graph.Feasible d
  maximum : T.graph.maxDegree = d
  bad : ¬ T.graph.Colorable d
  color : T.graph.bundleSupport.Colorable p

private theorem after_five {n d p r : ℕ} (S : Stage n 0 d p r) (pos : 0 < n) :
    Example S.T n d p r ∧ S.T.graph.Regular d := by
  let G := S.T.graph
  have empty := card_eq_zero.mp S.size
  have nv : Nonempty S.T.Vertex := Fintype.card_pos_iff.mp (S.order_eq.symm ▸ pos : 0 < S.T.graph.order)
  obtain ⟨v⟩ := nv
  obtain ⟨M,perfect,twice⟩ := S.cover
  have overall : G.maxDegree = d := le_antisymm (Finset.sup_le fun x _ => (S.regular x).le)
    ((S.regular v).symm.le.trans (G.degree_le_maxDegree v))
  refine ⟨⟨S.order_eq,S.connected,?_,G.feasible_of_matchingCover (t := 2) (by decide)
    ⟨M,fun j => (perfect j).1,twice⟩,overall,S.bad,S.proper.colorable_support G⟩,S.regular⟩
  intro u v
  by_contra! h
  rcases S.simple_away _ _ h with hu | hv <;> simp [empty] at *

private theorem after_four {n d p r : ℕ} (S : Stage (n+1) 1 d p r) (even : Even (n+1)) (room : 4 ≤ n) :
    ∃ T : FiniteGraph, Example T n d p r := by
  obtain ⟨z,only⟩ := card_eq_one.mp S.size
  let R := S.T.graph
  let X := (univ : Finset S.T.Vertex).erase z
  let T : FiniteGraph := { Vertex := X, Edge := R.inducedEdges X, graph := R.vertexDeletion z }
  let H := T.graph
  have ord : T.graph.order = n := by
    change Fintype.card X = n
    rw [Fintype.card_coe]
    have eq := card_erase_add_one (mem_univ z)
    change X.card+1 = (univ : Finset S.T.Vertex).card at eq
    exact Nat.succ.inj (eq.trans ((card_univ).trans S.order_eq))
  obtain ⟨M,perfect,twice⟩ := S.cover
  have cov := R.matchingCover_inducedOn (t := 2) (d := 2*d) ⟨M,fun j => (perfect j).1,twice⟩ X
  have f : H.Feasible d := H.feasible_of_matchingCover (t := 2) (by decide) cov
  have positive : ∃ v ∈ X, R.multiplicity z v = 0 := by
    by_contra! all
    have hz : z ∈ S.X := only ▸ mem_singleton_self _
    obtain ⟨w,away,spoke⟩ := S.spoke z hz
    have hw : w ∈ X := mem_erase.mpr ⟨fun h => away (h ▸ hz),mem_univ _⟩
    have le := sum_le_sum (s := X.erase w) (f := fun _ => 1)
      (fun v hv => Nat.pos_of_ne_zero (all v (mem_of_mem_erase hv)))
    have sum := WeightedPartition.sum_multiplicity R z
    have subset := sum_le_sum_of_subset_of_nonneg (f := R.multiplicity z) (subset_univ X) (by simp)
    rw [S.regular] at sum
    have xn : X.card = n := (Fintype.card_coe _).symm.trans ord
    rw [←add_sum_erase X (R.multiplicity z) hw] at subset
    rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem hw,xn] at le
    change n-1 ≤ ∑ v ∈ X.erase w, R.multiplicity z v at le
    change d-2 ≤ R.multiplicity z w at spoke
    omega
  obtain ⟨v,hv,zero⟩ := positive
  have degree : H.degree ⟨v,hv⟩ = d := (R.degree_vertexDeletion z ⟨v,hv⟩).trans (by
    rw [S.regular,swap_multiplicity R v z,zero,Nat.sub_zero])
  have max : H.maxDegree = d := le_antisymm (Finset.sup_le fun a _ => f.1 a)
    (degree.symm.le.trans (H.degree_le_maxDegree _))
  have vc : H.ProperVertex (fun a : X => S.color a.val) := fun e => S.proper e.val
  refine ⟨T,ord,S.delete_connected z (only ▸ mem_singleton_self _),?_,f,max,
    fun h => S.bad (R.colorable_of_vertexDeletion z S.regular (by change Even S.T.graph.order; rw [S.order_eq]; exact even) h),vc.colorable_support H⟩
  intro a b
  change (R.inducedOn X).multiplicity a b ≤ r
  rw [R.multiplicity_inducedOn]
  by_contra! high
  rcases S.simple_away _ _ high with ha | hb
  · exact (mem_erase.mp a.property).1 (mem_singleton.mp (only ▸ ha))
  · exact (mem_erase.mp b.property).1 (mem_singleton.mp (only ▸ hb))

theorem families_of_gadget {p m d r : ℕ} (L : Gadget p m d r) (large : 5 ≤ p) (pos : 0 < m)
    (rp : 0 < r) (dp : 3 ≤ d) :
    (∃ T : FiniteGraph, Example T (8*p*m+1) d p r) ∧
    ∃ T : FiniteGraph, Example T (10*p*m) d p r ∧ T.graph.Regular d := by
  let s := 2*p*m-2
  have size : 2 ≤ 2*p*m := by nlinarith
  obtain ⟨S₀⟩ := start_stage_cap rp dp large
  obtain ⟨S₁⟩ := replace_stage_cap (t := 4) S₀ L (by omega) (by omega) size
  obtain ⟨S₂⟩ := replace_stage_cap (t := 3) S₁ L (by omega) (by omega) size
  obtain ⟨S₃⟩ := replace_stage_cap (t := 2) S₂ L (by omega) (by omega) size
  obtain ⟨S₄⟩ := replace_stage_cap (t := 1) S₃ L (by omega) (by omega) size
  obtain ⟨S₅⟩ := replace_stage_cap (t := 0) S₄ L (by omega) (by omega) size
  have block : 2*p*m = s+2 := (Nat.sub_add_cancel size).symm
  have n4 : 10+s+s+s+s = (8*p*m+1)+1 := by rw [show 8*p*m = 4*(2*p*m) by ring,block]; omega
  have n5 : 10+s+s+s+s+s = 10*p*m := by rw [show 10*p*m = 5*(2*p*m) by ring,block]; omega
  obtain ⟨T₁,one⟩ := after_four (n := 8*p*m+1) (n4 ▸ S₄) ⟨4*p*m+1,by ring⟩
    (by nlinarith)
  obtain ⟨two,reg⟩ := after_five S₅ (by omega)
  exact ⟨⟨T₁,one⟩,S₅.T,n5 ▸ two,reg⟩

theorem both_families (k m : ℕ) (large : 4 ≤ k) (pos : 0 < m) :
    (∃ T : FiniteGraph, Example T (8*(k+1)*m+1) (2*k*m) (k+1)) ∧
    ∃ T : FiniteGraph, Example T (10*(k+1)*m) (2*k*m) (k+1) ∧ T.graph.Regular (2*k*m) := by
  let _ : NeZero m := ⟨pos.ne'⟩
  obtain ⟨L⟩ := multipartite_gadget k m (by omega)
  exact families_of_gadget L (by omega) pos (by decide) (by nlinarith)

end Overfull.V64.ForbiddenExamples
