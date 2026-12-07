import Overfull.V64SharpBlockFamily
import Overfull.V64ContractionCounts

/-! Four equal disjoint tight odd sets inside the old shore, leaving
precisely its five unexpanded vertices outside the sets. -/

namespace Overfull.V64.SharpExpansion

open Finset
open scoped Classical

def FourBlockShore {V E : Type*} [Fintype E] (G : Multigraph V E) (Z : Finset V) (D q : ℕ) : Prop :=
  ∃ X : Fin 4 → Finset V, G.TightFamily D X ∧ (∀ i, (X i).card = q-1 ∧ X i ⊆ Z) ∧
    (Z \ univ.biUnion X).card = 5

theorem fourBlockShore_of_data {V E : Type*} [Fintype E] {G : Multigraph V E} {Z : Finset V} {D r : ℕ}
    (hr : 0 < r) (large : 4*r ≤ D) (size : Z.card = 4*evenOrder D r hr+1)
    {X : Fin 4 → Finset V} (data : ∀ i, (X i).card = evenOrder D r hr-1 ∧ G.Tight D (X i) ∧ X i ⊆ Z)
    (disj : ∀ i j, i ≠ j → Disjoint (X i) (X j)) : FourBlockShore G Z D (evenOrder D r hr) := by
  have room := evenOrder_capacity D hr
  have lower : 3 ≤ evenOrder D r hr-1 := by
    by_contra! h
    have := Nat.mul_le_mul_left r (by omega : evenOrder D r hr-1 ≤ 2)
    omega
  have all : univ.biUnion X ⊆ Z := by
    intro a ha
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
    exact (data i).2.2 hi
  refine ⟨X,⟨fun i => ⟨(data i).1 ▸ lower,(data i).2.1⟩,disj⟩,fun i => ⟨(data i).1,(data i).2.2⟩,?_⟩
  rw [card_sdiff_of_subset all,card_biUnion (fun i _ j _ ne => disj i j ne)]
  simp only [fun i => (data i).1,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  omega

theorem singleton_boundary_card {V E : Type*} [Fintype E] (G : Multigraph V E) (z : V) :
    (G.boundaryEdges {z}).card = G.degree z := by
  have eq : G.boundaryEdges {z} = G.incidentEdges z := by
    ext e
    have ne := G.loopless e
    simp only [Multigraph.boundaryEdges,mem_filter,mem_univ,true_and,Multigraph.crosses_iff_ends,
      mem_singleton,Multigraph.mem_incidentEdges,Multigraph.Incident]
    grind
  exact congrArg card eq

end Overfull.V64.SharpExpansion
