import Overfull.PetersenContraction

/-! The second sharpness construction of v60 on the vertex set Fin n. -/

namespace Overfull
open SimpleGraph PetersenReplacement

theorem index_of_noncolorable {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (degree : G.maxDegree = d)
    (no : ¬ G.lineGraph.Colorable d) : G.lineGraph.chromaticNumber = (d+1 : ℕ) := by
  rw [Nat.cast_add,Nat.cast_one]
  apply chromaticNumber_eq_iff_colorable_not_colorable.mpr
  exact ⟨degree ▸ LeanPool.Vizing.lineGraph_colorable G,no⟩

open scoped Classical in
/-- For every degree at least three, a connected regular simple graph of the
claimed parity-dependent order is class two and satisfies every odd-set bound. -/
theorem v60_sharp_regular : ∀ d : ℕ, 3 ≤ d →
    let n := if Even d then 5*d+10 else 5*d+5
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.IsRegularOfDegree d ∧
      G.lineGraph.chromaticNumber = (d+1 : ℕ) ∧ NoOddOverfull G d := by
  classical
  intro d hd
  obtain ⟨r,rfl⟩ : ∃ r, d=r+3 := ⟨d-3,by omega⟩
  let n := if Even (r+3) then 5*(r+3)+10 else 5*(r+3)+5
  let idx : Node r ≃ Fin n := (Fintype.equivFin _).trans (finCongr (order_parity r))
  let G := (regularGraph r).comap idx.symm
  let iso : G ≃g regularGraph r := Iso.comap idx.symm _
  refine ⟨G,iso.connected_iff.mpr (connected r),?_,?_,?_⟩
  · intro v
    exact (iso.degree_eq v).symm.trans ((regular r).degree_eq _)
  · apply index_of_noncolorable G (iso.maxDegree_eq.trans (regular r).maxDegree_eq)
    exact fun hc => not_colorable r (hc.of_hom iso.symm.toCopy.toLineGraphEmbedding.toHom)
  · exact noOddOverfull_of_copy iso.toCopy (fun S _ => no_overfull r S)

end Overfull
