import Overfull.BoundaryReinsert
import Overfull.BoundaryBalanceClasses
import Overfull.FiveAssignedTargets

/-! On restoring internal edges the newly saturated exceptional vertices
can be subtracted from each adjusted component target. -/

namespace Overfull.BoundaryParity

open Finset SimpleGraph PaletteBounds BalancePaletteCounts KempeSelection BoundaryStars
open scoped Classical

variable {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    {J H : SimpleGraph V} [DecidableRel J.Adj] [DecidableRel H.Adj] {d : ℕ}

/-- Recover the target on the original ordinary component after the three
internal insertions. The added exceptional vertices are saturated in the
resulting colouring and contribute exactly one to each colour. -/
theorem remove_exceptional (g : J.lineGraph.Coloring (Fin d)) (f : H.lineGraph.Coloring (Fin d))
    (old : V→Option (Fin 5)) (component : Fin 5→L) (lab : V→L)
    (fixed : ∀ x i,old x=some i → lab x=component i) (p : Fin 5→ℕ)
    (full : ∀ x,old x=none → J.degree x=d)
    (initial : ∀ q c, (covered f (Function.Embedding.refl V) (univ.filter (fun x => lab x=q)) c:Bit) =
      ((univ.filter (fun x => lab x=q ∧ old x=none)).card:Bit)+∑ i∈univ.filter (fun i => component i=q),(p i:Bit))
    (preserve : ∀ q c,Even ((((univ.filter fun x => lab x=q).filter (fun x => hit g x c)).card:ℤ) -
      ((univ.filter fun x => lab x=q).filter (fun x => hit f x c)).card)) :
    ∀ q c,(covered g (Function.Embedding.refl V) (univ.filter (fun x => ∃ i,old x=some i ∧ component i=q)) c:Bit)=
      ∑ i∈univ.filter (fun i=>component i=q),(p i:Bit) := by
  classical
  intro q c
  let S := univ.filter (fun x => lab x=q)
  let E := univ.filter (fun x => lab x=q ∧ old x=none)
  let P := univ.filter (fun x => ∃ i,old x=some i ∧ component i=q)
  have split : S=E∪P := by
    ext v
    cases h : old v with
    | none => simp [S,E,P,h]
    | some i => simp [S,E,P,h,fixed v i h]
  have dis : Disjoint E P := disjoint_left.mpr (fun v ve vp => by
    obtain ⟨i,vi,_⟩ := (mem_filter.mp vp).2
    rw [(mem_filter.mp ve).2.2] at vi
    cases vi)
  have saturated (x : V) (hx : x∈E) : x∈endpoints g c := by
    obtain ⟨z,edge,paint⟩ := saturated_neighbor g (full x (mem_filter.mp hx).2.2) c
    exact (hit_iff_endpoint ..).mp ⟨⟨s(x,z),edge⟩,Sym2.mem_mk_left ..,paint⟩
  have sum : covered g (Function.Embedding.refl V) S c = E.card + covered g (Function.Embedding.refl V) P c := by
    unfold covered
    simp only [Function.Embedding.refl_apply]
    rw [split,filter_union,card_union_of_disjoint (dis.mono (filter_subset ..) (filter_subset ..)),
      filter_true_of_mem saturated]
  obtain ⟨t,e⟩ := preserve q c
  have ev : Even (((covered g (Function.Embedding.refl V) S c):ℤ)-covered f (Function.Embedding.refl V) S c) := by
    refine ⟨t,?_⟩
    simpa only [S,covered,Function.Embedding.refl_apply,hit_iff_endpoint] using e
  obtain ⟨k,hk⟩ := ev
  have equal : (covered g (Function.Embedding.refl V) S c:Bit) = covered f (Function.Embedding.refl V) S c :=
    bits.mpr (by omega)
  rw [sum,Nat.cast_add] at equal
  exact add_left_cancel (equal.trans (initial q c))

end Overfull.BoundaryParity
