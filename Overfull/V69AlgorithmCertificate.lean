import Overfull.V69AlgorithmQuotient
import Overfull.V69QuotientColorTheorem

/-! Returning the matching list with binary repetition counts for the
contraction of any four specified disjoint nontrivial tight odd sets. -/

namespace Overfull.V69.Algorithm

open Finset Overfull.V64 Overfull.V64.Multigraph

variable {n : ℕ}

def contractionColor (μ : Sym2 (Fin n) → ℕ) (D r k : ℕ) (X : Fin 4 → Finset (Fin n)) :=
  let W := outside X
  QuotientColor.solve (blockTable μ (numberedBlocks X W)) D r k (marked W)

theorem contractionColor_correct {c : ℝ} (cp : 0 < c) : ∃ k : ℕ,
    ∀ {n D r : ℕ} {E : Type} [Fintype E] {G : Multigraph (Fin n) E}
      (μ : Sym2 (Fin n) → ℕ) (_weights : ∀ p, μ p = (G.bundle p).card)
      (X : Fin 4 → Finset (Fin n)), G.TightFamily D X →
      0 < r → 0 < D → G.Feasible D → G.MultiplicityLE r → (r:ℝ)*n ≤ (5-c)*D →
      let W := outside X
      let F := numberedBlocks X W
      (∃ π : Fin n → Fin (4+W.card), ∀ i, vertexFiber π i = F i) ∧
      ∀ π : Fin n → Fin (4+W.card), (∀ i, vertexFiber π i = F i) →
        ((contractionColor μ D r k X).isSome ↔ (G.contract π).Colorable D) ∧
        ∀ L, contractionColor μ D r k X = some L →
          QuotientColor.Certificate (G.contract π) (blockTable μ F) D L ∧ L.length ≤ QuotientColor.outputBound (4+W.card) 4 k := by
  obtain ⟨k,solve⟩ := QuotientColor.quotient_coloring 4 cp
  refine ⟨k,?_⟩
  intro n D r E _ G μ weights X family hr pos feasible cap dense W F
  refine ⟨numbered_projection family.2,?_⟩
  intro π fibers
  have degrees := quotient_degree family fibers feasible
  have max : (G.contract π).maxDegree ≤ D := Finset.sup_le fun v _ => degrees v
  exact solve (G.contract π) (blockTable μ F) (numbered_weights weights family.2 fibers)
    (marked W) (marked_card W).le D r pos hr max (quotient_outer family hr cap dense)
    (fun _ hi _ hj _ => quotient_cap fibers cap hi hj)

end Overfull.V69.Algorithm
