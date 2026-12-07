import Overfull.V69CoverDecision

/-! Any vector of residual multiplicities bounded by the input can be
realized by retaining physical edge copies. The given cover is preserved. -/

namespace Overfull.V69.Cover

open Finset Overfull.V64

variable {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E)
open scoped Classical

theorem residual_graph (μ : Sym2 V → ℕ) (bounded : ∀ p, μ p ≤ (G.bundle p).card) :
    ∃ F : Finset E, ∀ p, ((G.onEdges F).bundle p).card = μ p := by
  choose keep subset size using fun p => exists_subset_card_eq (bounded p)
  let F := (univ : Finset (Sym2 V)).biUnion keep
  refine ⟨F,fun p => ?_⟩
  have original (p) (e : E) (he : e ∈ keep p) : G.unorderedEnds e = p :=
    G.mem_bundle_iff.mp (subset p he)
  have pick (e : E) (p) (inF : e ∈ F) (pair : G.unorderedEnds e = p) : e ∈ keep p := by
    obtain ⟨q,_,hq⟩ := mem_biUnion.mp inF
    exact (original q e hq).symm.trans pair ▸ hq
  rw [←size p]
  apply card_bij (fun (e : F) _ => e.val)
  · intro e he
    exact pick e.val p e.property ((G.onEdges F).mem_bundle_iff.mp he)
  · exact fun _ _ _ _ => Subtype.ext
  · intro e he
    have inF : e ∈ F := mem_biUnion.mpr ⟨p,mem_univ _,he⟩
    exact ⟨⟨e,inF⟩,(G.onEdges F).mem_bundle_iff.mpr (original p e he),rfl⟩

end Overfull.V69.Cover
