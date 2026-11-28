import Overfull.BoundaryParityColoring

/-! The two-edge switch through private neighbours of a single hub, the final
move in §4.2, Step 1. -/

namespace Overfull.BoundaryParity

open Finset SimpleGraph PaletteBounds KempeSelection BalancePaletteCounts
open scoped Classical

variable {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
  {J : SimpleGraph V} [DecidableRel J.Adj] {d : ℕ}

private def swapTwins (J : SimpleGraph V) (x y : V)
    (twins : ∀ z, J.Adj x z ↔ J.Adj y z) : J ≃g J := by
  let e := Equiv.swap x y
  have left (v w : V) : J.Adj (e v) w ↔ J.Adj v w := by
    by_cases hx : v=x
    · subst v; simpa [e] using (twins w).symm
    by_cases hy : v=y
    · subst v; simpa [e] using twins w
    · rw [show e v=v from Equiv.swap_apply_of_ne_of_ne hx hy]
  refine { toEquiv := e, map_rel_iff' := ?_ }
  intro v w
  change J.Adj (e v) (e w) ↔ J.Adj v w
  rw [left,J.adj_comm v, left,J.adj_comm w]

omit [Fintype V] [DecidableEq V] [DecidableRel J.Adj] in
private theorem hit_comap (f : J.lineGraph.Coloring (Fin d)) (e : J ≃g J) (v : V) (c : Fin d) :
    hit (f.comap e.toCopy.toLineGraphEmbedding.toHom) v c ↔ hit f (e v) c := by
  constructor
  · rintro ⟨p,hp,col⟩
    exact ⟨e.mapEdgeSet p,Sym2.mem_map.mpr ⟨v,hp,rfl⟩,col⟩
  · rintro ⟨p,hp,col⟩
    let q := e.mapEdgeSet.symm p
    have val : q.val.map e = p.val := congrArg Subtype.val (e.mapEdgeSet.apply_symm_apply p)
    have mem := Sym2.mem_map.mp (val ▸ hp : e v ∈ q.val.map e)
    obtain ⟨w,hw,eq⟩ := mem
    refine ⟨q,e.injective eq ▸ hw,?_⟩
    change f (e.mapEdgeSet q)=c
    rw [e.mapEdgeSet.apply_symm_apply,col]

omit [Fintype V] [DecidableEq V] [DecidableRel J.Adj] in
private theorem leaf_color (f : J.lineGraph.Coloring (Fin d)) {u x : V}
    (leaf : ∀ z, J.Adj x z ↔ z=u) (c : Fin d) :
    hit f x c ↔ f ⟨s(x,u), (leaf u).mpr rfl⟩=c := by
  constructor
  · rintro ⟨⟨p,hp⟩,hm,col⟩
    induction p using Sym2.inductionOn with
    | _ v w =>
      rcases Sym2.mem_iff.mp hm with rfl|rfl
      · obtain rfl := (leaf w).mp hp
        exact col
      · obtain rfl := (leaf v).mp (show J.Adj v x from hp).symm
        exact (congrArg f (Subtype.ext Sym2.eq_swap)).trans col
  · intro eq; exact ⟨_,Sym2.mem_mk_left ..,eq⟩

private theorem bit_covered (f : J.lineGraph.Coloring (Fin d)) (P : Finset V) (c : Fin d) :
    (covered f (Function.Embedding.refl V) P c:Bit) = ∑ v ∈ P, if hit f v c then (1:Bit) else 0 := by
  classical
  simp only [covered,Function.Embedding.refl_apply,hit_iff_endpoint,← Finset.sum_boole]

/-- Once two prescribed colours are on private leaves with a common hub,
interchanging them toggles exactly the two colours at exactly the two
labels. All other entries of the original parity table are unchanged. -/
theorem private_leaf_switch (f : J.lineGraph.Coloring (Fin d)) {u x y : V} (xy : x≠y)
    (first : ∀ z, J.Adj x z ↔ z=u) (second : ∀ z, J.Adj y z ↔ z=u)
    (P : L → Finset V) (target : L → Bit) {i j : L} (labX : ∀ l, x∈P l ↔ l=i)
    (labY : ∀ l, y∈P l ↔ l=j) {a b : Fin d} (ab : a≠b)
    (cx : f ⟨s(x,u),(first u).mpr rfl⟩=a) (cy : f ⟨s(y,u),(second u).mpr rfl⟩=b) :
    ∃ g : J.lineGraph.Coloring (Fin d), Switch (partDefect P target) f g i j a b := by
  classical
  let e := swapTwins J x y (fun z => (first z).trans (second z).symm)
  let g := f.comap e.toCopy.toLineGraphEmbedding.toHom
  have use (v c) : hit g v c ↔ hit f ((Equiv.swap x y) v) c := hit_comap f e v c
  have atX (c : Fin d) : hit f x c ↔ c=a := by rw [leaf_color f first,cx,eq_comm]
  have atY (c : Fin d) : hit f y c ↔ c=b := by rw [leaf_color f second,cy,eq_comm]
  have localChange (v : V) (c : Fin d) :
      (if hit g v c then (1:Bit) else 0) - (if hit f v c then 1 else 0) =
        ((if v=x then 1 else 0)-(if v=y then 1 else 0)) * ((if c=a then 1 else 0)-(if c=b then 1 else 0)) := by
    rw [use]
    by_cases vx : v=x
    · subst v
      by_cases ca : c=a <;> by_cases cb : c=b <;> simp_all
    by_cases vy : v=y
    · subst v
      by_cases ca : c=a <;> by_cases cb : c=b <;> simp_all
    · rw [Equiv.swap_apply_of_ne_of_ne vx vy]
      simp [vx,vy]
  refine ⟨g,?_⟩
  intro l c
  unfold partDefect
  rw [bit_covered,bit_covered]
  have delta := sum_congr (s₁ := P l) rfl (fun v _ => localChange v c)
  rw [sum_sub_distrib,←sum_mul,sum_sub_distrib] at delta
  simp only [sum_ite_eq'] at delta
  change _ = _ + ((if l=i then 1 else 0)-(if l=j then 1 else 0))*((if c=a then 1 else 0)-(if c=b then 1 else 0))
  simp only [labX,labY] at delta
  rw [←delta]
  ring

end Overfull.BoundaryParity
