import Overfull.V64SharpRounds
import Overfull.V64Reindex
import Overfull.V64ApplicationsPetersen

/-! A simple labeled multigraph on 2k+2 vertices can use the 2k+1
colors of the standard complete-graph factorization. -/

namespace Overfull.V69.Sharp

open Finset Overfull.V64 Overfull.V64.Multigraph Overfull.ReplacementGadget
open scoped Classical

theorem even_simple_palette {V E : Type} [Fintype V] [Fintype E] (G : Multigraph V E)
    {k : ℕ} (size : Fintype.card V = 2*k+2) (simple : G.MultiplicityLE 1) :
    G.Colorable (2*k+1) := by
  classical
  let P := (univ : Finset (SharpRounds.Round k 1))
  let R := SharpRounds.graph P
  have order : Fintype.card (Vertex k) = 2*k+2 := SharpRounds.order P
  let φ : V ≃ Vertex k := Fintype.equivOfCardEq (size.trans order.symm)
  let H := G.reindex φ (Equiv.refl E)
  have cap (u v) : H.multiplicity u v ≤ R.multiplicity u v := by
    obtain ⟨x,rfl⟩ := φ.surjective u
    obtain ⟨y,rfl⟩ := φ.surjective v
    rw [show H.multiplicity (φ x) (φ y) = _ from G.reindex_multiplicity φ (Equiv.refl E) x y]
    by_cases same : x=y
    · simp [same,G.multiplicity_self]
    · have diff := φ.injective.ne same
      obtain ⟨e,he⟩ := SharpRounds.exists_join P (a := (0 : Fin 1)) (mem_univ _) diff rfl
      exact (simple x y).trans (card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
  have sz : P.card = 2*k+1 := by simp [P,SharpRounds.Round,ZMod.card]
  obtain ⟨c,hc,_⟩ := SharpRounds.factorization P
  apply (G.reindex_colorable φ (Equiv.refl E)).mp
  apply H.colorable_of_multiplicity_le R cap
  exact sz ▸ (show R.Colorable P.card from ⟨c,hc⟩)

end Overfull.V69.Sharp
