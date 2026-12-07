import Overfull.V69SharpFiveProperties
import Overfull.V69SharpCrossingDeletion

/-! The last remaining clique in a four-clique contraction projects to one
of nine positions. Its internal copy multiplicities survive unchanged. -/

namespace Overfull.V69.Sharp

open Finset Overfull.V64 Overfull.V64.Multigraph
open scoped Classical

variable {D : ℕ} (s : FiveStage D) (i : Fin 5)

abbrev NinePositions (i : Fin 5) := Option (OtherPositions i)

def toNine : PartialVertex s i → NinePositions i
  | .inl _ => none
  | .inr w => some w

theorem nine_order : Fintype.card (NinePositions i) = 9 := by revert i; decide

noncomputable abbrev lastClique := vertexFiber (toNine s i) none

@[simp] theorem left_mem_clique (v : outerBlock s i) : Sum.inl v ∈ lastClique s i :=
  mem_vertexFiber.mpr rfl

@[simp] theorem right_out_clique (v : OtherPositions i) : Sum.inr v ∉ lastClique s i :=
  by simp [lastClique,toNine]

theorem nine_single (w : OtherPositions i) : vertexFiber (toNine s i) (some w) = {Sum.inr w} := by
  ext x
  cases x <;> simp [toNine]

def lastEquiv : outerBlock s i ≃ lastClique s i where
  toFun x := ⟨.inl x,left_mem_clique s i x⟩
  invFun x := match x with
    | ⟨.inl a,_⟩ => a
    | ⟨.inr b,h⟩ => (right_out_clique s i b h).elim
  left_inv _ := rfl
  right_inv x := by rcases x with ⟨a|b,h⟩; rfl; exact (right_out_clique s i b h).elim

theorem last_size : (lastClique s i).card = D := by
  have eq := Fintype.card_congr (lastEquiv s i)
  simpa only [Fintype.card_coe,(outer_full s i).1] using eq.symm

theorem pair_left (u v : outerBlock s i) : (partialGraph s i).multiplicity (.inl u) (.inl v) =
    (punctured s).multiplicity u.val v.val := by
  by_cases same : u = v
  · simp [same,Multigraph.multiplicity_self]
  · have ne : (Sum.inl u : PartialVertex s i) ≠ .inl v := fun h => same (Sum.inl.inj h)
    convert! ((punctured s).edgesBetween_fibers (collapse s i) ne).symm.trans
      (show ((punctured s).edgesBetween (vertexFiber (collapse s i) (.inl u))
        (vertexFiber (collapse s i) (.inl v))).card = _ by
        rw [collapse_fiber_left,collapse_fiber_left,(punctured s).edgesBetween_singletons] ) using 1
    congr 1
    apply Subsingleton.elim

theorem last_full (u v : lastClique s i) (diff : u ≠ v) : (partialGraph s i).multiplicity u.val v.val = 1 := by
  obtain ⟨a,rfl⟩ := (lastEquiv s i).surjective u
  obtain ⟨b,rfl⟩ := (lastEquiv s i).surjective v
  rw [show ((lastEquiv s i) a).val = .inl a from rfl,show ((lastEquiv s i) b).val = .inl b from rfl,pair_left]
  exact tight_clique _ (outer_full s i).1 (outer_full s i).2 (punctured_simple s) _ a.property _ b.property
    (fun eq => diff (congrArg (lastEquiv s i) (Subtype.ext eq)))

theorem last_regular (v : lastClique s i) : ((partialGraph s i).inducedOn (lastClique s i)).degree v = D-1 := by
  let J := (partialGraph s i).inducedOn (lastClique s i)
  have pair (u : lastClique s i) (ne : u ≠ v) : J.multiplicity v u = 1 :=
    ((partialGraph s i).multiplicity_inducedOn _ v u).trans (last_full s i _ _ ne.symm)
  rw [← WeightedPartition.sum_multiplicity,← sum_erase_add _ _ (mem_univ v),J.multiplicity_self,add_zero]
  change (∑ x ∈ univ.erase v, J.multiplicity v x) = D-1
  have eq := sum_congr (s₁ := univ.erase v) rfl (fun u hu => pair u (mem_erase.mp hu).1)
  simp only [eq,sum_const,card_erase_of_mem,mem_univ,card_univ,Fintype.card_coe,last_size,smul_eq_mul,Nat.mul_one]

theorem nine_tight (odd : Odd D) (w : NinePositions i) : (partialGraph s i).Tight D (vertexFiber (toNine s i) w) := by
  cases w with
  | some w => rw [nine_single]; exact (partialGraph s i).tight_singleton D _
  | none =>
    have sum := ((partialGraph s i).inducedOn (lastClique s i)).sum_degree
    simp only [last_regular,sum_const,card_univ,Fintype.card_coe,last_size,smul_eq_mul] at sum
    exact ⟨by change Odd (lastClique s i).card; rw [last_size]; exact odd,by rw [last_size]; exact sum.symm⟩

theorem nine_interiors (w : NinePositions i) :
    ((partialGraph s i).inducedOn (vertexFiber (toNine s i) w)).Colorable D := by
  cases w with
  | some w =>
    rw [nine_single]
    exact ⟨fun e => ((partialGraph s i).loopless e.val (by
      obtain ⟨a,b⟩ := (partialGraph s i).mem_inducedEdges.mp e.property
      exact (mem_singleton.mp a).trans (mem_singleton.mp b).symm)).elim,
      by intro _ e; exact ((partialGraph s i).loopless e.val (by
           obtain ⟨a,b⟩ := (partialGraph s i).mem_inducedEdges.mp e.property
           exact (mem_singleton.mp a).trans (mem_singleton.mp b).symm)).elim⟩
  | none =>
    apply simpleSmall
    · intro u v
      rw [(partialGraph s i).multiplicity_inducedOn]
      by_cases eq : u=v
      · simp [eq,Multigraph.multiplicity_self]
      · exact (last_full s i _ _ eq).le
    · rw [Fintype.card_coe,last_size]

end Overfull.V69.Sharp
