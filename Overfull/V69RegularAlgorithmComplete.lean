import Overfull.V69RegularAlgorithmWitness

/-! Every obstruction given by the regular structure theorem occurs in
the deterministic search. Its original Petersen names themselves form
one of the checked labelings. -/

namespace Overfull.V69.RegularAlgorithm

open Finset Overfull.V64 Overfull.V64.Multigraph Algorithm
open scoped Classical

variable {n D : ℕ} {E : Type} [Fintype E] {G : Multigraph (Fin n) E}
variable {μ : Sym2 (Fin n) → ℕ} (weights : ∀ p, μ p = (G.bundle p).card)

include weights in
theorem search_complete {q : ℕ} (structural : G.RegularStructure D q) {S : Finset (Shore n)}
    (contains : ∀ X, 3 ≤ X.card → G.Tight D X → X ∈ S) : (obstructions μ D S).Nonempty := by
  classical
  obtain ⟨X,fam,missing,_,m,R,obs,quot⟩ := structural
  obtain ⟨π,l,block,single,counts⟩ := quot.whole_projection
  let B := vertexFiber π
  have fiber (w) : vertexFiber π w = B w := rfl
  have five : (outside X).card = 5 := by
    convert! missing using 2
    ext x; simp [outside]
  have named (i) : ∃ w, B w=X i := ⟨l i,block i⟩
  have cells' (w) : B w ∈ cells X := by
    by_cases inRange : w ∈ Set.range l
    · obtain ⟨i,rfl⟩ := inRange
      exact mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,(block i).symm⟩)
    · obtain ⟨v,hv⟩ := single w inRange
      have proj : π v=w := mem_vertexFiber.mp (hv ▸ mem_singleton_self v)
      have out : v ∈ outside X := by
        apply mem_compl.mpr
        intro hit
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp hit
        rw [←block i,mem_vertexFiber,proj] at hi
        exact inRange ⟨i,hi.symm⟩
      exact mem_union_right _ (mem_image.mpr ⟨v,out,hv.symm⟩)
  have layoutOK : layout X B = true := by
    apply decide_eq_true
    refine ⟨named,fun v => ⟨π v,mem_vertexFiber.mpr rfl,?_⟩⟩
    exact fun w h => (mem_vertexFiber.mp h).symm
  have eq (a b) : pairWeight μ B a b = R.multiplicity a b := by
    rw [pair_contraction weights π B fiber]
    convert! counts a b using 1
  have test : petersenTest μ B = true := by
    apply decide_eq_true
    obtain ⟨_,_,supp,c,path,odd⟩ := obs
    refine ⟨fun a b => by rw [eq]; exact supp a b,c,c.injective,path,?_⟩
    simpa only [eq] using Nat.odd_iff.mp odd
  exact ⟨(X,B),mem_obstructions.mpr ⟨fun i => contains _ (fam.1 i).1 (fam.1 i).2,five,
    (tFamily_iff weights X).mpr fam,cells',layoutOK,test⟩⟩

end Overfull.V69.RegularAlgorithm
