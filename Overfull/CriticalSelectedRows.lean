import Overfull.CriticalFanOverlap
import Overfull.CriticalGoodColours

namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} (c : PEC G (Fin D))

noncomputable def selectedRows (q : ℝ) (x y : V) : Finset V :=
  (G.neighborFinset x).filter fun z => ∃ b∈badColours c q y, c.col x z=some b

omit [DecidableEq V] in
/-- Exactly the bad colours at y which are present at x index the
selected neighbours. Each such colour gives a different vertex. -/
theorem selected_count (q : ℝ) (x y : V) :
    (selectedRows c q x y).card + (badColours c q y ∩ missing c x).card =
    (badColours c q y).card := by
  classical
  let T := badColours c q y \ missing c x
  have sub : T⊆(missing c x)ᶜ := fun _ hb => mem_compl.mpr (mem_sdiff.mp hb).2
  let f : ↥T ↪ V := (Function.Embedding.subtypeMap (Function.Embedding.refl _) sub).trans (neighborColor c x)
  have edge (b : ↥T) : c.col x (f b)=some b.val := neighborColor_eq c x _
  have eq : univ.map f = selectedRows c q x y := by
    ext z
    constructor
    · intro h
      obtain ⟨b,_,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr (c.col_adj (edge b)),
        b.val,(mem_sdiff.mp b.property).1,edge b⟩
    · intro hz
      obtain ⟨_,b,hb,he⟩ := mem_filter.mp hz
      let b' : ↥T := ⟨b,mem_sdiff.mpr ⟨hb,fun h => (mem_missing ..).mp h z he⟩⟩
      exact mem_map.mpr ⟨b',mem_univ _,c.col_proper (edge b') he⟩
  rw [←eq,card_map,card_univ,Fintype.card_coe]
  dsimp only [T]
  exact card_sdiff_add_card_inter ..

theorem rows_lower {x y : V} (hole : Hole c y x) (nc : ¬G.lineGraph.Colorable D)
    (maximum : G.maxDegree ≤ D) {e : ℝ} (ep : 0<e) :
    ((badColours c ((1-e)*D) y).card:ℝ)-1/e ≤ (selectedRows c ((1-e)*D) x y).card := by
  have bound := (le_div_iff₀ ep).mpr (bad_missing_overlap c hole nc maximum e)
  have eq : ((selectedRows c ((1-e)*D) x y).card:ℝ) +
      (badColours c ((1-e)*D) y ∩ missing c x).card = (badColours c ((1-e)*D) y).card := by
    exact_mod_cast selected_count c ((1-e)*D) x y
  linarith

end Overfull.CaoChen
