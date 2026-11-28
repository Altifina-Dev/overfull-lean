import Overfull.Counting
import Overfull.Thresholds
import Mathlib.Data.Fintype.EquivFin

/-! Statements of the two main results of v60. The final two propositions
are proof targets. The lemmas preceding them are unconditional. -/

namespace Overfull

variable {V : Type*} (G : SimpleGraph V)

def NoOverfull (k : ℕ) : Prop :=
  ∀ X : Finset V, inducedEdgeCount G X ≤ k * (X.card / 2)

def NoOddOverfull (k : ℕ) : Prop :=
  ∀ X : Finset V, Odd X.card → inducedEdgeCount G X ≤ k * (X.card / 2)

/-- Any subgraph on a specified vertex set has at most the induced edge count.
This equates the vertex-set test with the manuscript's subgraph formulation. -/
theorem noOverfull_iff_all_subgraphs (k : ℕ) :
    NoOverfull G k ↔ ∀ (X : Finset V) (H : SimpleGraph (X : Set V)),
      H ≤ G.induce (X : Set V) → Nat.card H.edgeSet ≤ k * (X.card / 2) := by
  classical
  constructor
  · intro h X H hle
    let f (e : H.edgeSet) : (G.induce (X : Set V)).edgeSet :=
      ⟨e.val, SimpleGraph.edgeSet_mono hle e.property⟩
    have hi : Function.Injective f := fun _ _ hh =>
      Subtype.ext (congrArg (fun e : (G.induce (X : Set V)).edgeSet => e.val) hh)
    exact (Nat.card_le_card_of_injective f hi).trans (h X)
  · intro h X
    exact h X _ le_rfl

/-- Colors on the edges incident to a given vertex. -/
def incidentColor {k : ℕ} (C : G.lineGraph.Coloring (Fin k)) (v : V)
    (e : G.incidenceSet v) : Fin k := C ⟨e.val, e.property.1⟩

theorem incidentColor_injective {k : ℕ} (C : G.lineGraph.Coloring (Fin k)) (v : V) :
    Function.Injective (incidentColor G C v) := by
  intro e e' he
  by_contra hn
  have hd : (⟨e.val, e.property.1⟩ : G.edgeSet) ≠ ⟨e'.val, e'.property.1⟩ :=
    fun h => hn (Subtype.ext (congrArg (fun a : G.edgeSet => a.val) h))
  exact C.valid (SimpleGraph.lineGraph_adj_iff_exists.mpr
    ⟨hd, v, e.property.2, e'.property.2⟩) he

/-- At each vertex every color labels exactly one incident edge. -/
def OneFactorization (k : ℕ) : Prop :=
  ∃ C : G.lineGraph.Coloring (Fin k), ∀ v, Function.Bijective (incidentColor G C v)

variable [Fintype V] [DecidableRel G.Adj]

theorem chromaticIndex_eq_maxDegree_iff :
    G.lineGraph.chromaticNumber = G.maxDegree ↔ G.lineGraph.Colorable G.maxDegree := by
  classical
  constructor
  · intro h
    exact SimpleGraph.chromaticNumber_le_iff_colorable.mp h.le
  · intro hc
    apply le_antisymm hc.chromaticNumber_le
    apply SimpleGraph.le_chromaticNumber_iff_colorable.mpr
    rintro k ⟨C⟩
    apply G.maxDegree_le_of_forall_degree_le
    intro v
    simpa only [G.card_incidenceSet_eq_degree, Fintype.card_fin] using
      Fintype.card_le_of_injective _ (incidentColor_injective G C v)

theorem oneFactorization_iff_colorable_of_regular {d : ℕ} (reg : G.IsRegularOfDegree d) :
    OneFactorization G d ↔ G.lineGraph.Colorable d := by
  classical
  constructor
  · rintro ⟨C, _⟩
    exact ⟨C⟩
  · rintro ⟨C⟩
    refine ⟨C, fun v => (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨incidentColor_injective G C v, ?_⟩⟩
    rw [G.card_incidenceSet_eq_degree, reg.degree_eq v, Fintype.card_fin]

/-- The easy implication in Theorem 1.1 holds without any order bound. -/
theorem noOverfull_of_chromaticIndex_eq_maxDegree
    (h : G.lineGraph.chromaticNumber = G.maxDegree) : NoOverfull G G.maxDegree :=
  inducedEdgeCount_le_of_colorable ((chromaticIndex_eq_maxDegree_iff G).mp h)

omit [Fintype V] [DecidableRel G.Adj] in
/-- The easy implication in Theorem 1.3 holds even without regularity. -/
theorem noOddOverfull_of_oneFactorization {k : ℕ} (h : OneFactorization G k) :
    NoOddOverfull G k :=
  fun X _ => inducedEdgeCount_le_of_colorable ⟨h.choose⟩ X

/-- Theorem 1.1 (p. 2), using the chromatic number of the line graph for
the chromatic index. Every finite simple graph can be labelled by `Fin n`. -/
def GeneralCharacterization : Prop :=
  ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    2 * ((n - 1) / 8) ≤ G.maxDegree →
    (G.lineGraph.chromaticNumber = G.maxDegree ↔ NoOverfull G G.maxDegree)

/-- Theorem 1.3 (p. 3). There is no even-order hypothesis. -/
def RegularCharacterization : Prop :=
  ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ), G.IsRegularOfDegree d → 2 * (n / 10) ≤ d →
    (OneFactorization G d ↔ NoOddOverfull G d)

end Overfull
