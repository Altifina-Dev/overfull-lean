import Overfull.V64WeightedPartition
import Overfull.V64WeightedWalks

/-! Row sums and cuts in the double cover of a multigraph, with every
parallel edge included in its endpoint bundle. -/

namespace Overfull.V64.WeightedPartition

open Finset Overfull.Refinement Overfull.Partition Overfull.V64.WeightedRefinement
open scoped Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (G : Multigraph V E)

omit [DecidableEq V] in
theorem sum_multiplicity (v : V) : ∑ u, G.multiplicity v u = G.degree v := by
  classical
  have one (e : E) : (∑ u : V, if G.Joins v u e then 1 else 0 : ℕ) =
      if G.Incident v e then 1 else 0 := by
    obtain ⟨a,b,h⟩ : ∃ a b, G.ends e = (a,b) := ⟨_,_,rfl⟩
    have ne : a ≠ b := by simpa [h] using G.loopless e
    by_cases ha : v = a
    · subst v
      simp [Multigraph.Joins, Multigraph.Incident, h, ne, eq_comm]
    · by_cases hb : v = b
      · subst v
        simp [Multigraph.Joins, Multigraph.Incident, h, ne, eq_comm]
      · simp [Multigraph.Joins, Multigraph.Incident, h, ha, hb, Ne.symm ha, Ne.symm hb]
  calc
    _ = ∑ u, ∑ e, if G.Joins v u e then 1 else 0 := by
      simp [Multigraph.multiplicity, Multigraph.parallelEdges]
    _ = ∑ e, ∑ u, if G.Joins v u e then 1 else 0 := sum_comm
    _ = ∑ e, if G.Incident v e then 1 else 0 := sum_congr rfl fun e _ => one e
    _ = _ := by simp [Multigraph.degree, Multigraph.incidentEdges]

omit [DecidableEq V] in
theorem full_sheet_row (z : V × Bool) : row (sheetWeight G) univ z = G.degree z.1 := by
  rcases z with ⟨u,b⟩
  rw [row, Fintype.sum_prod_type, ← sum_multiplicity G]
  cases b <;> simp [sheetWeight]

omit [Fintype V] [DecidableEq V] in
theorem sheet_symm (x y : V × Bool) : sheetWeight G (x,y) = sheetWeight G (y,x) := by
  have eq : G.parallelEdges x.1 y.1 = G.parallelEdges y.1 x.1 := by
    ext e
    simp [Multigraph.parallelEdges, Multigraph.Joins, or_comm]
  simp [sheetWeight, eq_comm, Multigraph.multiplicity, eq]

omit [Fintype V] [DecidableEq V] in
theorem sheet_cap {r : ℕ} (cap : G.MultiplicityLE r) (x y : V × Bool) :
    sheetWeight G (x,y) ≤ r := by
  unfold sheetWeight
  split <;> first | exact Nat.zero_le _ | exact cap _ _

omit [DecidableEq V] in
theorem initial_sheet_loss {Δ r : ℕ} (degrees : ∀ v, G.degree v ≤ Δ) :
    loss (sheetWeight G) (fun _ => ()) ((Δ : ℝ)/r) r =
      2 * (∑ v, ((Δ-G.degree v : ℕ) : ℝ)) / r := by
  have eq : fiber (fun _ : V × Bool => ()) () = univ := by simp [fiber]
  rw [loss_eq, Fintype.sum_prod_type]
  simp only [eq, full_sheet_row, Fintype.sum_bool, ← sub_div, ← Nat.cast_sub (degrees _)]
  simp [two_mul, add_mul, sum_add_distrib, div_eq_mul_inv, sum_mul]

omit [Fintype V] [DecidableEq V] in
theorem normalized_row {r : ℕ} (hr : 0 < r) (cap : G.MultiplicityLE r)
    (W : Finset (V × Bool)) (S : Finset W) (x : W) :
    WeightedWalks.row (WeightedWalks.sheetCellWeights (WeightedWalks.bundleWeights G hr cap) W)
      S x = (row (sheetWeight G) (S.map (Function.Embedding.subtype _)) x.val : ℝ)/r := by
  unfold WeightedWalks.row
  simp only [WeightedWalks.sheetCellWeights_eq_multiplicity]
  simp [row, div_eq_mul_inv, sum_mul]

omit [Fintype V] [DecidableEq V] in
theorem normalized_cut {r : ℕ} (hr : 0 < r) (cap : G.MultiplicityLE r)
    (W : Finset (V × Bool)) (S T : Finset W) :
    WeightedWalks.between (WeightedWalks.sheetCellWeights (WeightedWalks.bundleWeights G hr cap) W)
      S T = (crossingMass (sheetWeight G) (S.map (Function.Embedding.subtype _))
        (T.map (Function.Embedding.subtype _)) : ℝ)/r := by
  unfold WeightedWalks.between
  simp only [normalized_row]
  simp [crossingMass, div_eq_mul_inv, sum_mul]

end Overfull.V64.WeightedPartition
