import Overfull.V64Multigraph
import Overfull.V64Thresholds
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Minimal

/-! The structural statement of Theorem 1.4 in the December 6 manuscript.
A subgraph specifies both its vertices and its individual edge copies.
Contraction is described by the fibers of the quotient map and the number
of surviving copies between each pair of distinct quotient vertices. -/

namespace Overfull.V64

open Finset
open scoped Classical

namespace Multigraph

variable {V E : Type*} (G : Multigraph V E) [vertices : Fintype V] [Fintype E]

/-- Retain the specified edge labels, allowing isolated vertices. -/
def onEdges (F : Finset E) : Multigraph V F where
  ends e := G.ends e.val
  loopless e := G.loopless e.val

def Tight (D : ℕ) (X : Finset V) : Prop :=
  Odd X.card ∧ 2 * G.inducedEdgeCount X = D * (X.card - 1)

def TightFamily {k : ℕ} (D : ℕ) (X : Fin k → Finset V) : Prop :=
  (∀ i, 3 ≤ (X i).card ∧ G.Tight D (X i)) ∧
  ∀ i j, i ≠ j → Disjoint (X i) (X j)

noncomputable def deficiency (D : ℕ) : ℕ := ∑ v, (D - G.degree v)

/-- Inclusion orders both the vertex set and the set of individual copies. -/
def NoncolorableSubgraph (D : ℕ) (S : Finset V × Finset E) : Prop :=
  S.2 ⊆ G.inducedEdges S.1 ∧ ¬ (G.onEdges S.2).Colorable D

def MinimalObstruction (D : ℕ) (S : Finset V × Finset E) : Prop :=
  Minimal (G.NoncolorableSubgraph D) S

include vertices in
theorem exists_minimalObstruction {D : ℕ} (h : ¬ G.Colorable D) :
    ∃ S, G.MinimalObstruction D S := by
  classical
  apply exists_minimal_of_wellFoundedLT
  refine ⟨(univ, univ), ?_, ?_⟩
  · intro e _
    exact G.mem_inducedEdges.mpr ⟨mem_univ _, mem_univ _⟩
  · rintro ⟨color, proper⟩
    apply h
    refine ⟨fun e => color ⟨e, mem_univ _⟩, ?_⟩
    intro v e f he hf same
    exact congrArg Subtype.val
      (@proper v ⟨e, mem_univ _⟩ ⟨f, mem_univ _⟩ he hf same)

end Multigraph

/-- Two pentagons indexed cyclically, with steps one and two, and five spokes. -/
abbrev PetersenVertex := Bool × Fin 5

def PetersenAdjacent (u v : PetersenVertex) : Prop :=
  if u.1 = v.1 then
    let step : Fin 5 := if u.1 then 2 else 1
    v.2 = u.2 + step ∨ u.2 = v.2 + step
  else u.2 = v.2

/-- The family ℛ_Δ. The odd cycle can be any pentagon of the Petersen graph. -/
def PetersenObstruction {E : Type*} [Fintype E] (R : Multigraph PetersenVertex E) (D : ℕ) : Prop :=
  R.Feasible D ∧ R.Regular D ∧
  (∀ u v, 0 < R.multiplicity u v ↔ PetersenAdjacent u v) ∧
  ∃ cycle : Fin 5 ↪ PetersenVertex,
    (∀ i, PetersenAdjacent (cycle i) (cycle (i+1))) ∧
    Odd (∑ i, R.multiplicity (cycle i) (cycle (i+1)))

namespace Multigraph

variable {V E : Type*} (G : Multigraph V E) [Fintype V] [Fintype E]

/-- Contract the sets in the induced subgraph on U. All other fibers are
singletons, except for the deleted Petersen vertex, whose fiber is empty. -/
def PetersenQuotient {k : ℕ} (U : Finset V) (X : Fin k → Finset V)
    {F : Type*} [Fintype F] (R : Multigraph PetersenVertex F) (deleted : Option PetersenVertex) : Prop :=
  ∃ (π : U → PetersenVertex) (labels : Fin k ↪ PetersenVertex),
    (∀ i, some (labels i) ≠ deleted ∧
      X i = U.filter (fun v => ∃ h : v ∈ U, π ⟨v,h⟩ = labels i)) ∧
    (∀ u, u ∉ Set.range labels →
      ((univ : Finset U).filter (fun v => π v = u)).card =
        if some u = deleted then 0 else 1) ∧
    ∀ u v, u ≠ v → some u ≠ deleted → some v ≠ deleted →
      ((G.inducedEdges U).filter fun e =>
        ∃ (h₁ : (G.ends e).1 ∈ U) (h₂ : (G.ends e).2 ∈ U),
          let p := (π ⟨(G.ends e).1,h₁⟩, π ⟨(G.ends e).2,h₂⟩)
          p = (u,v) ∨ p = (v,u)).card = R.multiplicity u v

/-- The four-set description of J in part (2), including inducedness. -/
def DescribedObstruction (D : ℕ) (X : Fin 4 → Finset V)
    (S : Finset V × Finset E) : Prop :=
  S.2 = G.inducedEdges S.1 ∧ G.Tight D S.1 ∧
  (univ.biUnion X ⊆ S.1) ∧ (S.1 \ univ.biUnion X).card = 5 ∧
  ∃ (b : ℕ) (R : Multigraph PetersenVertex (Fin b)) (z : PetersenVertex),
    PetersenObstruction R D ∧ G.PetersenQuotient S.1 X R (some z)

def RegularStructure (D q : ℕ) : Prop :=
  ∃ X : Fin 5 → Finset V, G.TightFamily D X ∧
    ((univ : Finset V) \ univ.biUnion X).card = 5 ∧
    (G.order = 5*q → ∀ i, (X i).card = q-1) ∧
    ∃ (b : ℕ) (R : Multigraph PetersenVertex (Fin b)),
      PetersenObstruction R D ∧ G.PetersenQuotient univ X R none

def GeneralStructure (D : ℕ) : Prop :=
  (∃ X : Fin 4 → Finset V, G.TightFamily D X) ∧
    ∀ X : Fin 4 → Finset V, G.TightFamily D X →
      ∀ S, G.MinimalObstruction D S ↔ G.DescribedObstruction D X S

def EndpointStructure (D r q : ℕ) : Prop :=
  G.GeneralStructure D ∧
    ∀ X : Fin 4 → Finset V, G.TightFamily D X → ∀ S, G.DescribedObstruction D X S →
      S.1.card = 4*q+1 ∧ (∀ i, (X i).card = q-1) ∧
      (G.order = 4*q+1 → S = (univ, univ) ∧ G.deficiency D = D ∧
        ∀ e, (G.onEdges (univ.erase e)).Colorable D) ∧
      (G.order = 4*q+2 → ∀ u ∉ S.1,
        G.degree u = D - G.deficiency D / 2 ∧ G.degree u ≤ 4*r-1)

end Multigraph

/-- The existence assertion at the end of part (3), uniformly for sufficiently
large Δ/r. Vertex and edge labels run over finite initial segments. -/
def EndpointSharpness (L : ℕ) : Prop :=
  ∀ (D r : ℕ) (hr : 0 < r), 0 < D → L*r ≤ D →
    let q := evenOrder D r hr
    ∃ (m : ℕ) (G : Multigraph (Fin (4*q+2)) (Fin m)),
      G.Feasible D ∧ G.MultiplicityLE r ∧ D < G.chromaticIndex ∧
      ∀ X : Fin 4 → Finset (Fin (4*q+2)), G.TightFamily D X →
        ∀ S, G.DescribedObstruction D X S → ∀ u ∉ S.1, G.degree u = 4*r-1

/-- Theorem 1.4 as a proposition. Its proof for arbitrary multiplicities
is an explicit dependency of the characterizations derived from it. -/
def StructureTheorem : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∃ n₀ : ℕ, 0 < n₀ ∧
    (∀ (n m D r : ℕ) (hr : 0 < r) (G : Multigraph (Fin n) (Fin m)),
      n₀ ≤ n → 0 < D → G.Feasible D → G.MultiplicityLE r → D < G.chromaticIndex →
      let q := evenOrder D r hr
      (G.Regular D → (r:ℝ)*n ≤ (6-c)*D → G.RegularStructure D q) ∧
      ((r:ℝ)*n ≤ (5-c)*D → G.GeneralStructure D) ∧
      (n = 4*q+1 ∨ n = 4*q+2 → G.EndpointStructure D r q)) ∧
    ∃ L, EndpointSharpness L

end Overfull.V64
