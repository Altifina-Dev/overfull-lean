import Overfull.V64VertexDeletion
import Overfull.V64CutCounts

/-! Extend a coloring on the complement of a block to every crossing
copy while keeping the colors at all exterior vertices distinct. -/

namespace Overfull.V69.Sharp

open Finset Overfull.V64 Overfull.V64.Multigraph
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E)

theorem exterior_palette {D : ℕ} (B : Finset V) (bound : ∀ v, G.degree v ≤ D)
    (colored : (G.inducedOn Bᶜ).Colorable D) :
    ∃ C : E → Fin D, ∀ v ∉ B, ∀ e f, G.Incident v e → G.Incident v f → C e = C f → e=f := by
  classical
  obtain ⟨c,hc⟩ := colored
  let F := G.inducedEdges Bᶜ
  choose p keep using G.palette_extension bound (G.proper_onEdges_of_inducedOn hc)
  let outside (e : E) := if (G.ends e).1 ∈ B then (G.ends e).2 else (G.ends e).1
  have hits (e : E) : G.Incident (outside e) e := by
    unfold outside
    split <;> simp [Incident]
  let C (e : E) := if h : e ∈ F then c ⟨e,h⟩ else p (outside e) ⟨e,G.mem_incidentEdges.mpr (hits e)⟩
  have atV (v : V) (hv : v ∉ B) (e : E) (he : G.Incident v e) :
      C e = p v ⟨e,G.mem_incidentEdges.mpr he⟩ := by
    by_cases h : e ∈ F
    · exact (dite_eq_left h).trans (keep v ⟨e,G.mem_incidentEdges.mpr he⟩ h).symm
    · have inner : (G.ends e).1 ∈ B ∨ (G.ends e).2 ∈ B := by
        simp [F] at h
        tauto
      have eq : outside e = v := by
        unfold outside Incident at *
        split <;> grind
      have trans {a b : V} (eq : a=b) (ha : e ∈ G.incidentEdges a) (hb : e ∈ G.incidentEdges b) :
          p a ⟨e,ha⟩ = p b ⟨e,hb⟩ := by subst b; rfl
      exact (dite_eq_right h).trans (trans eq _ _)
  refine ⟨C,?_⟩
  intro v hv e f he hf same
  rw [atV v hv e he,atV v hv f hf] at same
  exact congrArg Subtype.val ((p v).injective same)

end Overfull.V69.Sharp
