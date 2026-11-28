import Overfull.BoundaryInitialLabels

/-! The exceptional vertices of the original five-label boundary graph. -/

namespace Overfull.BoundaryApplication

open Finset SimpleGraph PaletteBounds BoundaryParity
open scoped Classical

variable {n d k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (part : Fin n→Option (Fin k)) {α : ℝ}

noncomputable def initialHubs (d : ℕ) : Finset (LabelVertices G d) :=
  (univ.filter (fun v => part v=none)).map Function.Embedding.inl

theorem hub_data (h : BoundaryRepairData (d:=d) α G part) :
    let U := initialHubs G part d
    let tag := initialLabel G (d:=d) part h.parts.2.1
    let J := boundaryGraph G d part
    (∀ v, tag v=none ↔ v∈U) ∧ (U.card:ℝ)≤α*d ∧
      (∀ v∈U,J.degree v=d) ∧ ∀ v∉U,(J.degree v:ℝ)≤α*d := by
  intro U tag J
  have ex (v) : tag v=none ↔ v∈U := by
    cases v with
    | inl v => cases hv : part v <;> simp [tag,initialLabel,U,initialHubs,hv]
    | inr l => simp [tag,initialLabel,U,initialHubs]
  refine ⟨ex,by simpa [U,initialHubs] using h.exceptional_count,?_,?_⟩
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
    exact h.exceptional_degree u (mem_filter.mp hu).2
  · rintro (v|v) hv
    · exact h.other_degree v (fun eq => hv ((ex _).mp (by simp [tag,initialLabel,eq])))
    · exact h.leaf_degree v

end Overfull.BoundaryApplication
