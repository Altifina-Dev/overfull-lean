import Overfull.V64CriticalFactorTheorem
import Overfull.V64GeneralClassStructure

/-! No block of the feasible critical graph in Corollary 12.1 contains
a proper nontrivial tight odd set; deleting any other vertex leaves
an internal neighbor at every given block vertex. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {G : Multigraph V E} {d : ℕ}

theorem Critical.family_card {X : Fin 4 → Finset V} (crit : G.Critical d)
    (classification : G.GeneralStructure d) (family : G.TightFamily d X) :
    (∑ i, (X i).card) + 5 = G.order := by
  obtain ⟨S,hS⟩ := G.exists_minimalObstruction crit.2.2.1
  obtain rfl : (univ,univ) = S := (crit.subgraph_eq_top G hS.1).symm
  have full := (classification.2 X family _).mp hS
  have five : ((univ : Finset V) \ univ.biUnion X).card = 5 := full.2.2.2.1
  have h := card_sdiff_add_card (t := univ.biUnion X) (s := (univ : Finset V))
  rw [five,union_eq_left.mpr (subset_univ _),card_univ,card_biUnion (fun i _ j _ ij => family.2 i j ij)] at h
  exact (Nat.add_comm _ _).trans h

theorem Critical.no_proper_tight_block {X : Fin 4 → Finset V} (crit : G.Critical d)
    (classification : G.GeneralStructure d) (family : G.TightFamily d X) (i : Fin 4)
    {A : Finset V} (small : A ⊂ X i) (size : 3 ≤ A.card) : ¬ G.Tight d A := by
  intro tight
  let Y (j : Fin 4) := if j = i then A else X j
  have sub (j : Fin 4) : Y j ⊆ X j := by
    by_cases h : j = i
    · simpa [Y,h] using small.le
    · simp [Y,h]
  have fam : G.TightFamily d Y := by
    refine ⟨?_,fun a b ne => (family.2 a b ne).mono (sub a) (sub b)⟩
    intro j
    by_cases h : j = i
    · simpa [Y,h] using And.intro size tight
    · simpa [Y,h] using family.1 j
  have before := crit.family_card classification family
  have after := crit.family_card classification fam
  have eq : ∑ j, (Y j).card = ∑ j, (X j).card := by omega
  have same := (sum_eq_sum_iff_of_le (fun j (_ : j ∈ (univ : Finset (Fin 4))) =>
    card_le_card (sub j))).mp eq i (mem_univ i)
  have different := card_lt_card small
  simpa [Y] using (different.ne (by simpa [Y] using same)).elim

omit [Fintype V] in
theorem two_internal_neighbors {B : Finset V} (tight : G.Tight d B) (large : 5 ≤ B.card)
    (feasible : G.Feasible d) (irreducible : ∀ A ⊂ B, 3 ≤ A.card → ¬ G.Tight d A)
    {w u : V} (hw : w ∈ B) (hu : u ∈ B) (ne : w ≠ u) :
    ∃ e ∈ G.inducedEdges B, G.Incident w e ∧ ¬ G.Incident u e := by
  by_contra! h
  let A := (B.erase w).erase u
  have ukeep : u ∈ B.erase w := mem_erase.mpr ⟨ne.symm,hu⟩
  have size : A.card+2 = B.card := by
    have := card_erase_add_one hw
    have := card_erase_add_one ukeep
    change ((B.erase w).erase u).card+2 = B.card
    omega
  have subset : A ⊆ B := (erase_subset _ _).trans (erase_subset _ _)
  have proper : A ⊂ B := lt_of_le_of_ne subset (fun eq => by
    have := congrArg Finset.card eq
    omega)
  obtain ⟨k,hk⟩ := tight.1
  have odd : Odd A.card := ⟨k-1,by omega⟩
  have inclusion : G.inducedEdges B ⊆ G.inducedEdges A ∪ G.incidentEdges u := by
    intro e he
    by_cases hit : G.Incident u e
    · exact mem_union_right _ (G.mem_incidentEdges.mpr hit)
    · have also : ¬ G.Incident w e := fun hw => hit (h e he hw)
      have ends := G.mem_inducedEdges.mp he
      simp only [Incident,not_or] at hit also
      exact mem_union_left _ (G.mem_inducedEdges.mpr
        ⟨mem_erase.mpr ⟨Ne.symm hit.1,mem_erase.mpr ⟨Ne.symm also.1,ends.1⟩⟩,
         mem_erase.mpr ⟨Ne.symm hit.2,mem_erase.mpr ⟨Ne.symm also.2,ends.2⟩⟩⟩)
  have cut : G.inducedEdgeCount B ≤ G.inducedEdgeCount A + G.degree u :=
    (card_le_card inclusion).trans (card_union_le ..)
  have distribute : d*(B.card-1) = d*(A.card-1)+2*d := by
    rw [show B.card-1 = (A.card-1)+2 by omega,Nat.mul_add,Nat.mul_comm d 2]
  have old := tight.2
  have cap := feasible.2 A odd
  have du := feasible.1 u
  exact irreducible A proper (by omega) ⟨odd,by omega⟩

end Overfull.V64.Multigraph
