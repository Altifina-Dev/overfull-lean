import Overfull.V69RegularAlgorithmSearch

/-! Correctness of the ten-position certificate. A name is supplied for
every part of the partition, so the certificate identifies the actual
contracted Petersen multigraph and every original vertex in each fiber. -/

namespace Overfull.V69.RegularAlgorithm

open Finset Overfull.V64 Overfull.V64.Multigraph Algorithm
open scoped Classical

variable {n D : ℕ} {E : Type} [Fintype E] {G : Multigraph (Fin n) E}
variable {μ : Sym2 (Fin n) → ℕ} (weights : ∀ p, μ p = (G.bundle p).card)

include weights in
theorem tFamily_iff (X : Five n) : tFamily μ D X = true ↔ G.TightFamily D X := by
  simp only [tFamily,decide_eq_true_eq,weightBetween_self weights,TightFamily,Tight,Nat.odd_iff]

/-- The order on the Petersen vertices, the constituent shores, and the
odd pentagon are all part of the mathematical witness. -/
def Witness (G : Multigraph (Fin n) E) (D : ℕ) (X : Five n) (B : Parts n) : Prop :=
  G.TightFamily D X ∧ (outside X).card = 5 ∧
  (∀ i, ∃ w, B w=X i) ∧ (∀ w, (∃ i, B w = X i) ∨ ∃ v, B w={v}) ∧
  ∃ π : Fin n → PetersenVertex, (∀ w, vertexFiber π w = B w) ∧ PetersenObstruction (G.contract π) D

private theorem cells_type {X : Five n} {T : Shore n} (mem : T ∈ cells X) :
    (∃ i, T=X i) ∨ ∃ v, T={v} := by
  rcases mem_union.mp mem with h|h
  · obtain ⟨i,_,eq⟩ := mem_image.mp h
    exact .inl ⟨i,eq.symm⟩
  · obtain ⟨u,_,eq⟩ := mem_image.mp h
    exact .inr ⟨u,eq.symm⟩

private theorem fibers_apart {π : Fin n → PetersenVertex} {B : Parts n}
    (fib : ∀ w, vertexFiber π w = B w) {a b : PetersenVertex} (ne : a ≠ b) : Disjoint (B a) (B b) := by
  rw [←fib,←fib]
  exact disjoint_left.mpr fun _ h1 h2 => ne ((mem_vertexFiber.mp h1).symm.trans (mem_vertexFiber.mp h2))

include weights in
theorem pair_contraction (π : Fin n → PetersenVertex) (B : Parts n) (fib : ∀ w, vertexFiber π w = B w)
    (u v : PetersenVertex) : pairWeight μ B u v = (G.contract π).multiplicity u v := by
  by_cases eq : u=v
  · simp [eq,pairWeight,Multigraph.multiplicity_self]
  · rw [pairWeight,ite_eq_right eq,weightBetween_edges weights (fibers_apart fib eq),←fib,←fib]
    convert! G.edgesBetween_fibers π eq using 1
    congr 1
    apply Subsingleton.elim

include weights in
theorem search_sound {S : Finset (Shore n)} {X : Five n} {B : Parts n}
    (hit : (X,B) ∈ obstructions μ D S) (feasible : G.Feasible D) (regular : G.Regular D) :
    Witness G D X B ∧ ¬ G.OneFactorization D := by
  obtain ⟨_,five,family,parts,layoutOK,petersen⟩ := mem_obstructions.mp hit
  have fam := (tFamily_iff weights X).mp family
  obtain ⟨named,unique⟩ := of_decide_eq_true layoutOK
  let π (v : Fin n) := (unique v).choose
  have fibers (w) : vertexFiber π w = B w := by
    ext v
    rw [mem_vertexFiber]
    exact ⟨fun h => h ▸ (unique v).choose_spec.1,fun inc => ((unique v).choose_spec.2 w inc).symm⟩
  have tight (w) : G.Tight D (vertexFiber π w) := by
    rw [fibers]
    rcases cells_type (parts w) with ⟨i,eq⟩ | ⟨v,eq⟩
    · exact eq ▸ (fam.1 i).2
    · exact eq ▸ G.tight_singleton D v
  obtain ⟨support,c,hc,adj,odd⟩ := of_decide_eq_true petersen
  have obs : PetersenObstruction (G.contract π) D := by
    refine ⟨?_,?_,?_,⟨c,hc⟩,adj,?_⟩
    · convert! G.feasible_contract π feasible tight using 1
    · convert! G.regular_contract π feasible regular tight using 1
    · intro u v
      rw [←pair_contraction weights π B fibers]
      exact support u v
    · rw [Nat.odd_iff]
      change (∑ i, (G.contract π).multiplicity (c i) (c (i+1))) % 2 = 1
      simpa only [pair_contraction weights π B fibers] using odd
  refine ⟨⟨fam,five,named,fun w => cells_type (parts w),π,fibers,obs⟩,?_⟩
  intro factor
  exact obs.not_colorable (G.colorable_contract ((G.colorable_iff_oneFactorization_of_regular regular).mpr factor) π (fun w _ => tight w))

end Overfull.V69.RegularAlgorithm
