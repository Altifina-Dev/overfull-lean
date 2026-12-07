import Overfull.V64ApplicationsCriticalDensity
import Overfull.V64StructureUniform
import Overfull.V64SplittingCritical

/-! Equality examples for the critical average-degree bound. There is one
singleton part and k pairs; take r copies of every interpart edge, then
restore one edge inside one of the pairs. -/

namespace Overfull.V64.CriticalEquality

open Finset
open scoped Classical

abbrev Vertex (k : ℕ) := Option (Fin k × Bool)

def part {k : ℕ} (u : Vertex k) := u.map Prod.fst

def support (k : ℕ) : SimpleGraph (Vertex k) where
  Adj u v := part u ≠ part v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

private theorem base_joins {k r : ℕ} (e : (support k).edgeSet × Fin r) (u v : Vertex k) :
    (uniformCopies (support k) r).Joins u v e ↔ e.1.val = s(u,v) := by
  change e.1.val.out = (u,v) ∨ e.1.val.out = (v,u) ↔ _
  conv_rhs => rw [← e.1.val.out_eq,Sym2.eq_iff]
  simp only [Prod.ext_iff]

private theorem base_join_exists {k r : ℕ} (hr : 0 < r) {u v : Vertex k} (ne : part u ≠ part v) :
    ∃ e, (uniformCopies (support k) r).Joins u v e :=
  ⟨(⟨s(u,v),ne⟩,⟨0,hr⟩),(base_joins ..).mpr rfl⟩

private theorem base_missing {k r : ℕ} {u v : Vertex k} (same : part u = part v) :
    (uniformCopies (support k) r).multiplicity u v = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  have pair := (base_joins e u v).mp (mem_filter.mp he).2
  have edge : s(u,v) ∈ (support k).edgeSet := pair ▸ e.1.property
  exact edge same

private theorem degree_none (k : ℕ) : (support k).degree none = 2*k := by
  have eq : (support k).neighborFinset none = univ.erase none := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    cases v <;> simp [support,part]
  rw [← SimpleGraph.card_neighborFinset_eq_degree,eq,card_erase_of_mem (mem_univ _)]
  simp [Vertex,Nat.mul_comm]

private theorem degree_some {k : ℕ} (u : Fin k × Bool) : (support k).degree (some u) = 2*k-1 := by
  let pair : Finset (Vertex k) := {some (u.1,false),some (u.1,true)}
  have eq : (support k).neighborFinset (some u) = univ \ pair := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    cases v with
    | none => simp [support,part,pair]
    | some v =>
      obtain ⟨a,b⟩ := v
      cases b <;> simp [support,part,pair,eq_comm]
  have two : pair.card = 2 := by simp [pair]
  rw [← SimpleGraph.card_neighborFinset_eq_degree,eq,card_sdiff_of_subset (subset_univ pair),two]
  simp [Vertex,Nat.mul_comm]

variable {k r : ℕ} (s : Fin k)
local notation "R" => uniformCopies (support k) r
local notation "x" => (some (s,false) : Vertex k)
local notation "y" => (some (s,true) : Vertex k)

noncomputable def graph (r : ℕ) := (uniformCopies (support k) r).addCopy (some (s,false)) (some (s,true)) (by simp)

theorem order : (graph s r).order = 2*k+1 := by simp [Multigraph.order,Vertex,Nat.mul_comm]

theorem cap (rp : 0 < r) : (graph s r).MultiplicityLE r := by
  intro u v
  rw [graph,Multigraph.multiplicity_addCopy]
  split_ifs with h
  · rcases h with h | h <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    · rw [base_missing (u := x) (v := y) rfl]
      omega
    · rw [base_missing (u := y) (v := x) rfl]
      omega
  · simpa using uniformCopies_multiplicityLE (support k) r u v

theorem maximum (rp : 0 < r) : (graph s r).maxDegree = r*(2*k) := by
  have center : (graph s r).degree none = r*(2*k) := by simp [graph,uniformCopies_degree,degree_none]
  apply le_antisymm _ (center ▸ (graph s r).degree_le_maxDegree none)
  apply Finset.sup_le
  rintro (_ | u) _
  · exact center.le
  · rw [graph,Multigraph.degree_addCopy,uniformCopies_degree,degree_some]
    have kp : 0 < k := Nat.zero_lt_of_lt s.isLt
    have eq : r*(2*k-1)+r = r*(2*k) := by rw [← Nat.mul_add_one]; congr 1; omega
    split_ifs <;> omega

theorem connected (rp : 0 < r) : (graph s r).Connected := by
  apply ((graph s r).connected_iff_edgePredicates).mpr
  refine ⟨⟨none⟩,?_⟩
  intro P stable
  have center (u : Vertex k) : P none ↔ P u := by
    cases u with
    | none => rfl
    | some v =>
      obtain ⟨e,he⟩ := @base_join_exists k r rp none (some v) (by simp [part])
      have eq : P ((R).ends e).1 ↔ P ((R).ends e).2 := stable (some e)
      rcases he with h | h
      · simpa [h] using eq
      · simpa [h] using eq.symm
  exact fun u v => (center u).symm.trans (center v)

include s in
theorem full_edge_count :
    2 * Fintype.card (Option ((support k).edgeSet × Fin r)) = r*(2*k)*(2*k) + 2 := by
  have sum := (R).sum_degree
  rw [Fintype.sum_option,uniformCopies_degree,degree_none] at sum
  simp_rw [uniformCopies_degree,degree_some] at sum
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at sum
  have positive : 0 < k := Nat.zero_lt_of_lt s.isLt
  have shift : 2*k - 1 + 1 = 2*k := by omega
  have mult := congrArg (fun n => (k*2)*(r*n)) shift
  simp only [Nat.mul_add,Nat.mul_one] at mult
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Nat.mul_add,Nat.mul_one]
  nlinarith only [sum,mult]

end Overfull.V64.CriticalEquality
