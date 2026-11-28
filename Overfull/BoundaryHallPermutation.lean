import Overfull.RestoreLinks
import Overfull.BoundaryStarColors

/-! Choose the actual permutation for a large link while other links are
being reattached. Rows use the original ordinary degree and columns use
the size of the current colour class. -/

namespace Overfull.BoundaryDetach

open Finset SimpleGraph BoundaryStars KempeSelection BalancePaletteCounts PaletteBounds
open scoped Classical

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    {J : SimpleGraph V} [DecidableRel J.Adj] {d : ℕ}

theorem hall_permutation (f : J.lineGraph.Coloring (Fin d)) (tip : A ↪ V) (reserved : A ↪ Fin d)
    {α : ℝ} (threshold : 5≤α*d) (large : 8*α*d≤(Fintype.card A:ℝ))
    (degree : ∀ a,(J.degree (tip a):ℝ)≤α*d)
    (classes : ∀ c, ((colorClass f c).card:ℝ)≤α*d+5) :
    ∃ π : Equiv.Perm A, ∀ a, ¬hit f (tip a) (reserved (π a)) := by
  classical
  apply RestoreLinks.half_matching (fun a b => hit f (tip a) (reserved b)) rfl
  · intro a
    let failed := univ.filter (fun b => hit f (tip a) (reserved b))
    have map : failed.map reserved⊆colorsAt f (tip a) (fun _ => True) := by
      intro c hc
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hc
      exact not_not.mp (fun h => color_missing h ((mem_filter.mp hb).2))
    have count := card_le_card map
    simp only [card_map,card_colorsAt,filter_true_of_mem (fun _ _ => trivial),card_neighborFinset_eq_degree] at count
    have rr : (failed.card:ℝ)≤J.degree (tip a) := by exact_mod_cast count
    have realBound : 2*(failed.card:ℝ)≤Fintype.card A := by linarith only [rr,degree a,threshold,large]
    exact_mod_cast realBound
  · intro b
    let failed := univ.filter (fun a => hit f (tip a) (reserved b))
    have map : failed.map tip ⊆ endpoints f (reserved b) := by
      intro v hv
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hv
      exact (hit_iff_endpoint ..).mp (mem_filter.mp ha).2
    have count := card_le_card map
    simp only [card_map,card_endpoints] at count
    have rr : (failed.card:ℝ)≤2*(colorClass f (reserved b)).card := by exact_mod_cast count
    have realBound : 2*(failed.card:ℝ)≤Fintype.card A := by linarith only [rr,classes (reserved b),threshold,large]
    exact_mod_cast realBound

end Overfull.BoundaryDetach
