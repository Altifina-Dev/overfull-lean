import Overfull.CriticalFanDefects
import Overfull.CriticalIntersections

namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} (c : PEC G (Fin D))

omit [DecidableEq V] in
/-- The identity for bad colours also holds at an endpoint of the deleted
edge when its opposite endpoint has degree below q. -/
theorem bad_card_of_covered {z : V} {q : ℝ}
    (cover : ∀ w, G.Adj z w → q≤G.degree w → c.col z w≠none) :
    (badColours c q z).card+G.degree z=D+(CriticalDischarging.lowerNeighbors G q z).card := by
  classical
  let U := (badColours c q z)ᶜ
  have used : U⊆(missing c z)ᶜ := by
    intro b hb
    exact mem_compl.mpr fun free => (mem_compl.mp hb) (mem_filter.mpr ⟨mem_univ _,Or.inl ((mem_missing ..).mp free)⟩)
  let f : ↥U ↪ V := (Function.Embedding.subtypeMap (Function.Embedding.refl _) used).trans (neighborColor c z)
  have edge (b : ↥U) : c.col z (f b)=some b.val := neighborColor_eq c z _
  let H := (G.neighborFinset z).filter (fun w => ¬(G.degree w:ℝ)<q)
  have onto : univ.map f = H := by
    ext w
    constructor
    · intro h
      obtain ⟨b,_,rfl⟩ := mem_map.mp h
      refine mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr (c.col_adj (edge b)),fun low => ?_⟩
      exact (mem_compl.mp b.property) (mem_filter.mpr ⟨mem_univ _,Or.inr ⟨_,edge b,low⟩⟩)
    · intro h
      obtain ⟨near,high⟩ := mem_filter.mp h
      obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp (cover w ((G.mem_neighborFinset ..).mp near) (le_of_not_gt high))
      have ub : b∈U := by
        apply mem_compl.mpr
        intro bad
        obtain free|⟨v,hv,low⟩ := (mem_filter.mp bad).2
        · exact free w hb
        · exact high ((c.col_proper hv hb) ▸ low)
      let b' : ↥U := ⟨b,ub⟩
      exact mem_map.mpr ⟨b',mem_univ _,c.col_proper (edge b') hb⟩
  have eq := congrArg Finset.card onto
  simp only [card_map,card_univ,Fintype.card_coe,U,card_compl,Fintype.card_fin] at eq
  have parts := card_filter_add_card_filter_not (s:=G.neighborFinset z) (fun w => (G.degree w:ℝ)<q)
  change (CriticalDischarging.lowerNeighbors G q z).card + H.card = _ at parts
  rw [G.card_neighborFinset_eq_degree] at parts
  have cap := card_le_univ (badColours c q z)
  rw [Fintype.card_fin] at cap
  omega

omit [DecidableEq V] in
theorem bad_card_at_hole {x y : V} (hole : Hole c y x) {q : ℝ} (low : (G.degree x:ℝ)<q) :
    (badColours c q y).card+G.degree y=D+(CriticalDischarging.lowerNeighbors G q y).card := by
  apply bad_card_of_covered c
  intro w adj high
  exact hole.2.2 _ _ adj fun eq => by
    rcases Sym2.eq_iff.mp eq with ⟨_,rfl⟩|⟨rfl,_⟩
    · exact (not_lt_of_ge high) low
    · exact hole.1.ne rfl

/-- Bounded intersections rule out all but a bounded number of neighbours
with a positive fraction of bad colours. The two bounds are uniform over
the critical graph and the colouring of its deleted edge. -/
theorem sparse_bad_rows {r : ℝ} (rp : 0<r) (h t : ℕ) :
    ∃ N K : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    {d : ℕ} (f : PEC H (Fin d)) (q : ℝ) (S : Finset W), N≤d →
    (∀ z⊆S, h<z.card → ∀ u : Finset (Fin d), u.card=t → ¬∀ i∈z, u⊆badColours f q i) →
    (S.filter (fun i => r*d≤((badColours f q i).card:ℝ))).card ≤ K := by
  obtain ⟨N,K,common⟩ := CriticalDischarging.common_colours_at_density rp h t
  refine ⟨N,K,?_⟩
  intro W _ _ H _ d f q S large incompat
  classical
  by_contra! many
  obtain ⟨z,some,hz,u,hu,all⟩ := common _ (badColours f q) (by simpa using large) many
    (fun i hi => by simpa using (mem_filter.mp hi).2)
  exact incompat z (some.trans (filter_subset ..)) hz u hu all

end Overfull.CaoChen
