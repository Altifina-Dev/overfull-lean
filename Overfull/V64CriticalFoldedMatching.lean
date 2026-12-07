import Overfull.V64CriticalDoubledGraph

/-! Identifying the two copies of the missed vertex in the auxiliary
perfect matching produces a simple subgraph of degree two there and one
everywhere else. Every edge avoids the original matching pairs. -/

namespace Overfull.V64.CriticalMatching

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {H : SimpleGraph V} {N : Pairing H} {y : V}

theorem perfect_edge {J : SimpleGraph V} {M : Pairing J} (perf : M.missed = ∅) (u : V) :
    J.Adj u (M.mate u) :=
  M.edge _ (fun h => notMem_empty _ (perf ▸ (M.mem_missed u).mpr h))

variable (M : Pairing (doubled N y)) (perf : M.missed = ∅)

def folded : SimpleGraph V where
  Adj u v := ∃ x, base y x = u ∧ base y (M.mate x) = v
  symm := ⟨fun _ _ ⟨x,hu,hv⟩ => ⟨M.mate x,hv,by rwa [M.inv x]⟩⟩
  loopless := ⟨fun _ ⟨x,hu,hv⟩ => (perfect_edge perf x).1.ne (hu.trans hv.symm)⟩

theorem folded_adj {u v : V} (adj : (folded M perf).Adj u v) : H.Adj u v ∧ N.mate u ≠ v := by
  obtain ⟨x,rfl,rfl⟩ := adj
  exact perfect_edge perf x

omit [Fintype V] in
private theorem eq_of_base_ne {x x' : Option V} (eq : base y x = base y x') (ne : base y x ≠ y) : x = x' := by
  cases x <;> cases x' <;> simp_all [base]

theorem folded_degree (u : V) : (folded M perf).degree u = if u = y then 2 else 1 := by
  let S := (univ : Finset (Option V)).filter fun x => base y x = u
  let other (x : Option V) := base y (M.mate x)
  have sides : (folded M perf).neighborFinset u = S.image other := by
    ext v
    rw [SimpleGraph.mem_neighborFinset,mem_image]
    change (∃ x, base y x = u ∧ base y (M.mate x) = v) ↔ _
    simp [S,other]
  have inj : Set.InjOn other S := by
    intro x hx x' hx' eq
    have e := (mem_filter.mp hx).2.trans (mem_filter.mp hx').2.symm
    by_cases h : base y x = y
    · have diff := (perfect_edge perf x).1.ne
      have ne : base y (M.mate x) ≠ y := fun k => diff (h.trans k.symm)
      exact M.inv.injective (eq_of_base_ne eq ne)
    · exact eq_of_base_ne e h
  rw [← SimpleGraph.card_neighborFinset_eq_degree,sides,card_image_of_injOn inj]
  by_cases eq : u = y
  · have s : S = {none,some y} := by
      ext x
      cases x <;> simp [S,base,eq]
    simp [s,eq]
  · have s : S = {some u} := by
      ext x
      change x ∈ (univ.filter fun z => base y z = u) ↔ x ∈ ({some u} : Finset _)
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      cases x with
      | none => exact ⟨fun h => (eq h.symm).elim,fun h => nomatch h⟩
      | some v => exact ⟨congrArg some,Option.some.inj⟩
    simp [s,eq]

end Overfull.V64.CriticalMatching
