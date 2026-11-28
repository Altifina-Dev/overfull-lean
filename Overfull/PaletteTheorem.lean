import Overfull.PaletteCompletionCycle
import Overfull.NativeResidualWeights

namespace Overfull
open Finset SimpleGraph

/-- Theorem 2.3 of the v60 manuscript, with parameters chosen before
the graph and with both geometries on their original vertex sets. -/
theorem prescribed_palette_theorem : PrescribedPaletteTheorem := by
  intro b bp L odd len
  let β := min b 1
  have pos : 0<β := lt_min bp zero_lt_one
  obtain ⟨j,eq⟩ := odd
  have eqL : L=2*j+1 := by omega
  subst L
  have hj : 1≤j := by omega
  obtain ⟨ε,ep,weights⟩ := NativeResidualWeights.fractional j hj (show 0<β/2 by positivity)
  obtain ⟨η,hη,M,hM,use⟩ := PaletteFinish.completion_cycle pos (min_le_right _ _) j hj ep weights
  refine ⟨η,hη,M,hM,?_⟩
  intro n d G _ s P H
  apply use n d G s P
  refine {H with walks := ?_}
  intro u v huv
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (H.walks u v huv)

end Overfull
