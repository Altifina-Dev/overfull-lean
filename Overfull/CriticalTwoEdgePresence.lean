import Overfull.CriticalTwoEdges

/-! Moving a hole reverses the roles of the two fan vertices. In
particular a colour going to a low neighbour of the first vertex must
actually occur at the second one. -/

namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} (c : PEC G (Fin D))

theorem occurs_at_tip {x y z : V} (hole : Hole c x y) (nc : ¬G.lineGraph.Colorable D)
    (maximum : G.maxDegree≤D) {a b : Fin D} (edge : c.col x z=some a)
    (free : c.IsFree y a) (ab : a≠b) {q : ℝ} (dx : (G.degree x:ℝ)+q≤D)
    (bad : b∈badColours c q y) : ¬c.IsFree z b := by
  intro missingB
  obtain ⟨f,hf,xy,off,_,_,fz⟩ := shift_hole hole edge free
  obtain ⟨w,col,high⟩ := two_edges_other_free f hf nc maximum xy
    ((fz a).mpr (Or.inr rfl)) ((fz b).mpr (Or.inl missingB)) ab dx
  have yx := hole.1.ne.symm
  have yz : y≠z := fun eq => by rw [←eq,hole.2.1] at edge; contradiction
  have wx : w≠x := by
    intro eq
    rw [eq,f.col_symm y x,xy] at col
    exact ab (Option.some.inj col)
  have apart₁ : s(y,w)≠s(x,y) := fun eq => (Sym2.eq_iff.mp eq).elim
    (fun h => yx h.1) (fun h => wx h.2)
  have apart₂ : s(y,w)≠s(x,z) := fun eq => (Sym2.eq_iff.mp eq).elim
    (fun h => yx h.1) (fun h => yz h.1)
  have original : c.col y w=some b := (off y w apart₁ apart₂).symm.trans col
  exact not_lt_of_ge high ((bad_iff c q y b).mp bad w original)

theorem missing_at_tip_subset {x y z : V} (hole : Hole c x y) (nc : ¬G.lineGraph.Colorable D)
    (maximum : G.maxDegree≤D) {a : Fin D} (edge : c.col x z=some a)
    (free : c.IsFree y a) {q : ℝ} (dx : (G.degree x:ℝ)+q≤D) :
    missing c z ⊆ (badColours c q y ∪ missing c x)ᶜ := by
  intro b hb
  have mb := (mem_missing ..).mp hb
  have ab : a≠b := fun eq => mb x (eq ▸ (c.col_symm z x).trans edge)
  apply mem_compl.mpr
  rintro used
  rcases mem_union.mp used with byBad|byFree
  · exact occurs_at_tip c hole nc maximum edge free ab dx byBad mb
  · obtain ⟨w,col,_⟩ := two_edges_from_missing c hole nc maximum edge free ((mem_missing ..).mp byFree)
    exact mb w col

end Overfull.CaoChen
