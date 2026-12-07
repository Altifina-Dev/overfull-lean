import Overfull.V69SharpTightShore

/-! Five disjoint nontrivial tight shores in the six-clique example
must each have the size of one clique. -/

namespace Overfull.V69.Sharp

open Finset Overfull.V64

open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {G : Multigraph V E}

theorem no_five_cover {D : ℕ} (large : 5 ≤ D) (order : Fintype.card V = 6*D+4)
    (sizes : ∀ X, G.Tight D X → X.card = 1 ∨ X.card = D ∨ Xᶜ.card = 1 ∨ Xᶜ.card = D)
    {X : Fin 5 → Finset V} (family : G.TightFamily D X) :
    (univ \ univ.biUnion X).card = D+4 := by
  let U := univ.biUnion X
  have cardinal : U.card = ∑ i, (X i).card := card_biUnion (fun i _ j _ diff => family.2 i j diff)
  have size (i) := sizes (X i) (family.1 i).2
  have lower (i) : D ≤ (X i).card := by
    have := (family.1 i).1
    have h := size i
    rw [card_compl,order] at h
    omega
  have exactSize (i) : (X i).card = D := by
    have rest : 4*D ≤ ∑ j ∈ univ.erase i, (X j).card := calc
      _ = ∑ _j ∈ (univ : Finset (Fin 5)).erase i, D := by simp [card_erase_of_mem]
      _ ≤ _ := sum_le_sum (fun j _ => lower j)
    have total := sum_erase_add (univ : Finset (Fin 5)) (fun j => (X j).card) (mem_univ i)
    rw [←cardinal] at total
    have limit := U.card_le_univ
    have h := size i
    rw [card_compl,order] at h
    have := lower i
    omega
  rw [card_sdiff_of_subset (subset_univ _),card_univ,order]
  change 6*D+4-U.card = D+4
  simp [cardinal,exactSize]
  omega

end Overfull.V69.Sharp
