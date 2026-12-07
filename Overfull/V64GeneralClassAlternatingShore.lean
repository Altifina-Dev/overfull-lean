import Overfull.V69CoverFan
import Overfull.V64CriticalDeletionClasses

/-! The two-color path at a deleted copy in an otherwise colorable
graph. Its two missing colors have exactly one uncovered vertex each
in the component containing the ends. -/

namespace Overfull.V64.Multigraph

open Finset Kempe Overfull.V69.Cover
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {G : Overfull.V64.Multigraph V E}

theorem deletion_alternating_shore {D : ℕ} (e : E) (c : (univ.erase e) → Fin D)
    (hc : (G.onEdges (univ.erase e)).Proper c) (bad : ¬ G.Colorable D) {a b : Fin D}
    (ma : (G.ends e).1 ∈ G.uncoveredBy (deletionClass e c a))
    (mb : (G.ends e).2 ∈ G.uncoveredBy (deletionClass e c b)) :
    ∃ U : Finset V, (G.ends e).1 ∈ U ∧ (G.ends e).2 ∈ U ∧
      (∀ k ∈ insert e (deletionClass e c a ∪ deletionClass e c b), (G.ends k).1 ∈ U ↔ (G.ends k).2 ∈ U) ∧
      ∀ v ∈ U, (v ∈ G.uncoveredBy (deletionClass e c a) ↔ v = (G.ends e).1) ∧
        (v ∈ G.uncoveredBy (deletionClass e c b) ↔ v = (G.ends e).2) := by
  let x := (G.ends e).1
  let y := (G.ends e).2
  let J := G.onEdges (univ.erase e)
  let f : Coloring J (Fin D) := ⟨c,hc⟩
  let K := twoColors f a b
  let U := univ.filter (K.Reachable x)
  have miss (v : V) (i : Fin D) : v ∈ G.uncoveredBy (deletionClass e c i) ↔ ¬ hit f v i :=
    G.absent_deletionClass e c i v
  have xa := (miss x a).mp ma
  have yb := (miss y b).mp mb
  have xy : x ≠ y := G.loopless e
  have xu : x ∈ U := mem_filter.mpr ⟨mem_univ _,SimpleGraph.Reachable.rfl⟩
  have closed : Closed f a b U := by
    intro k hk
    have link := (adjacent_ends f a b hk).reachable
    simp only [U,mem_filter,mem_univ,true_and]
    exact ⟨fun h => h.trans link,fun h => h.trans link.symm⟩
  have yu : y ∈ U := by
    by_contra outside
    obtain ⟨g,vals⟩ := switch_closed f a b U closed
    apply bad (fill_from_ends e (Or.inl rfl) (Or.inr rfl) xy g (a := b) ?_ ?_)
    · change ¬hit g x b
      simpa only [switched_hit vals,xu,ite_true,Equiv.swap_apply_right] using xa
    · change ¬hit g y b
      simpa only [switched_hit vals,outside,ite_false] using yb
  have two (v : V) : K.degree v ≤ 2 := degree_two f a b v
  have other {v : V} (hv : v ∈ U) (vx : v ≠ x) (vy : v ≠ y)
      (hole : ¬hit f v a ∨ ¬hit f v b) : False :=
    LeanPool.Vizing.no_three_endpoints two xy vx.symm vy.symm
      (degree_one f a b x (.inl xa)) (degree_one f a b y (.inr yb)) (degree_one f a b v hole)
      (mem_filter.mp yu).2 (mem_filter.mp hv).2
  have ya : y ∉ G.uncoveredBy (deletionClass e c a) := G.disjoint_missing_at_ends e hc bad a ma
  have xb : x ∉ G.uncoveredBy (deletionClass e c b) := fun h => G.disjoint_missing_at_ends e hc bad b h mb
  refine ⟨U,xu,yu,?_,?_⟩
  · intro k hk
    rcases mem_insert.mp hk with rfl | both
    · exact ⟨fun _ => yu,fun _ => xu⟩
    · rcases mem_union.mp both with ha | hb
      · obtain ⟨keep,used⟩ := (mem_deletionClass e).mp ha
        exact closed ⟨k,keep⟩ (.inl used)
      · obtain ⟨keep,used⟩ := (mem_deletionClass e).mp hb
        exact closed ⟨k,keep⟩ (.inr used)
  · intro v hv
    refine ⟨⟨?_,fun eq => eq ▸ ma⟩,⟨?_,fun eq => eq ▸ mb⟩⟩
    · intro hole
      by_contra vx
      exact other hv vx (fun eq => ya (eq ▸ hole)) (.inl ((miss v a).mp hole))
    · intro hole
      by_contra vy
      exact other hv (fun eq => xb (eq ▸ hole)) vy (.inr ((miss v b).mp hole))

end Overfull.V64.Multigraph
