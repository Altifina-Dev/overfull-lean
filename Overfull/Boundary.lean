import Overfull.Statements
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! The private-leaf completion and boundary graph of Section 2.2. -/

namespace Overfull

variable {V : Type*}

/-- Leaves of different original vertices belong to disjoint fibres. -/
abbrev LeafVertices (a : V → ℕ) := V ⊕ (Σ v, Fin (a v))

private def leafAdj (H : SimpleGraph V) (a : V → ℕ) :
    LeafVertices a → LeafVertices a → Prop
  | .inl u, .inl v => H.Adj u v
  | .inl u, .inr l => u = l.1
  | .inr l, .inl u => u = l.1
  | .inr _, .inr _ => False

/-- Attach exactly `a v` leaves adjacent only to `v`. -/
def attachPrivateLeaves (H : SimpleGraph V) (a : V → ℕ) : SimpleGraph (LeafVertices a) where
  Adj := leafAdj H a
  symm := ⟨by
    rintro (u | l) (v | t) h
    · exact H.adj_symm h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (u | l)
    · exact H.loopless.irrefl u
    · exact id⟩

instance (H : SimpleGraph V) [DecidableEq V] [DecidableRel H.Adj] (a : V → ℕ) :
    DecidableRel (attachPrivateLeaves H a).Adj := by
  rintro (u | l) (v | t) <;> simp only [attachPrivateLeaves, leafAdj] <;> infer_instance

/-- Neighbors of an original vertex consist of its old neighbors and its
own new leaves. -/
private def originalNeighborEquiv (H : SimpleGraph V) (a : V → ℕ) (u : V) :
    (attachPrivateLeaves H a).neighborSet (.inl u) ≃ (H.neighborSet u ⊕ Fin (a u)) where
  toFun := by
    rintro ⟨v, h⟩
    rcases v with v | ⟨w, i⟩
    · exact .inl ⟨v, h⟩
    · change u = w at h
      subst w
      exact .inr i
  invFun := by
    rintro (⟨v, h⟩ | i)
    · exact ⟨.inl v, h⟩
    · exact ⟨.inr ⟨u, i⟩, rfl⟩
  left_inv := by
    rintro ⟨v, h⟩
    rcases v with v | ⟨w, i⟩
    · rfl
    · change u = w at h
      subst w
      rfl
  right_inv := by rintro (⟨v, h⟩ | i) <;> rfl

theorem attachPrivateLeaves_degree_original [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (a : V → ℕ) (u : V) :
    (attachPrivateLeaves H a).degree (.inl u) = H.degree u + a u := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  simpa [Fintype.card_sum, H.card_neighborSet_eq_degree] using
    Fintype.card_congr (originalNeighborEquiv H a u)

theorem attachPrivateLeaves_degree_leaf [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (a : V → ℕ) (l : Σ w, Fin (a w)) :
    (attachPrivateLeaves H a).degree (.inr l) = 1 := by
  apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
  refine ⟨.inl l.1, rfl, ?_⟩
  rintro (u | t) h
  · exact congrArg Sum.inl h
  · exact False.elim h

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The completed graph called `D` in the manuscript. -/
abbrev deficiencyCompletion (d : ℕ) := attachPrivateLeaves G (fun v => d - G.degree v)

theorem deficiencyCompletion_degree_original (d : ℕ) (h : G.maxDegree ≤ d) (u : V) :
    (deficiencyCompletion G d).degree (.inl u) = d := by
  rw [attachPrivateLeaves_degree_original]
  exact Nat.add_sub_of_le ((G.degree_le_maxDegree u).trans h)

theorem deficiencyCompletion_degree_leaf (d : ℕ) (l : Σ w, Fin (d - G.degree w)) :
    (deficiencyCompletion G d).degree (.inr l) = 1 :=
  attachPrivateLeaves_degree_leaf G _ l

/-- The part map takes value `none` on the exceptional set and `some i`
on the part indexed by `i`. -/
def exteriorGraph {k : ℕ} (part : V → Option (Fin k)) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ ∃ i, part u = some i ∧ part v = some i
  symm := ⟨fun _ _ ⟨h, he⟩ => ⟨h.symm, fun ⟨i, hv, hu⟩ => he ⟨i, hu, hv⟩⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

instance {k : ℕ} (part : V → Option (Fin k)) :
    DecidableRel (exteriorGraph G part).Adj := by
  intro u v
  change Decidable (G.Adj u v ∧ ¬ ∃ i, part u = some i ∧ part v = some i)
  infer_instance

/-- The boundary graph `J` uses the original deficiencies and removes all
edges whose two original endpoints lie in the same ordinary part. -/
abbrev boundaryGraph (d : ℕ) {k : ℕ} (part : V → Option (Fin k)) :=
  attachPrivateLeaves (exteriorGraph G part) (fun v => d - G.degree v)

omit [DecidableEq V] in
theorem boundary_adj_original (d : ℕ) {k : ℕ} (part : V → Option (Fin k)) (u v : V) :
    (boundaryGraph G d part).Adj (.inl u) (.inl v) ↔
      G.Adj u v ∧ ¬ ∃ i, part u = some i ∧ part v = some i := Iff.rfl

omit [DecidableEq V] in
theorem boundary_adj_leaf (d : ℕ) {k : ℕ} (part : V → Option (Fin k))
    (x : LeafVertices (fun v => d - G.degree v)) (l : Σ w, Fin (d - G.degree w)) :
    (boundaryGraph G d part).Adj x (.inr l) ↔ x = .inl l.1 := by
  cases x with
  | inl u => exact Sum.inl.inj_iff.symm
  | inr t => simp [boundaryGraph, attachPrivateLeaves, leafAdj]

/-- Every original edge at an exceptional vertex survives boundary deletion. -/
theorem boundary_degree_exceptional (d : ℕ) (h : G.maxDegree ≤ d) {k : ℕ}
    (part : V → Option (Fin k)) {u : V} (hu : part u = none) :
    (boundaryGraph G d part).degree (.inl u) = d := by
  have neigh : (exteriorGraph G part).neighborFinset u = G.neighborFinset u := by
    ext v
    rw [(exteriorGraph G part).mem_neighborFinset u v, G.mem_neighborFinset u v]
    change (G.Adj u v ∧ ¬ ∃ i, part u = some i ∧ part v = some i) ↔ G.Adj u v
    simp [hu]
  have hdegree := congrArg Finset.card neigh
  simp only [SimpleGraph.card_neighborFinset_eq_degree] at hdegree
  rw [attachPrivateLeaves_degree_original, hdegree]
  exact Nat.add_sub_of_le ((G.degree_le_maxDegree u).trans h)

/-- Every color of a boundary coloring is used at every exceptional vertex. -/
theorem boundary_exceptional_uses_all_colors (d : ℕ) (h : G.maxDegree ≤ d) {k : ℕ}
    (part : V → Option (Fin k)) {u : V} (hu : part u = none)
    (C : (boundaryGraph G d part).lineGraph.Coloring (Fin d)) :
    Function.Bijective (incidentColor (boundaryGraph G d part) C (.inl u)) := by
  classical
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨incidentColor_injective _ C _, ?_⟩
  rw [SimpleGraph.card_incidenceSet_eq_degree, Fintype.card_fin,
    boundary_degree_exceptional G d h part hu]

/-- Theorem 2.2, stated as an open proof obligation. Each color must be
missing at an even number of original vertices of each specified part. -/
def BoundaryColoringTheorem : Prop := by
  classical
  exact ∃ (α : ℝ) (d₁ : ℕ), 0 < α ∧ α < 1 ∧ 0 < d₁ ∧
    ∀ (n d k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (part : Fin n → Option (Fin k)),
    1 ≤ k → k ≤ 4 → (∀ i, ∃ v, part v = some i) →
    G.maxDegree ≤ d → max d₁ (2 * ((n - 1) / 8)) ≤ d → NoOddOverfull G d →
    ((Finset.univ.filter (fun v => part v = none)).card : ℝ) ≤ α * d →
    (∀ (i : Fin k) (v : Fin n), part v = some i →
      (1 - α) * d ≤ ((Finset.univ.filter (fun w => part w = some i ∧ G.Adj v w)).card : ℝ)) →
    (∃ (i : Fin k) (u v : Fin n), part u = some i ∧ part v = some i ∧ G.Adj u v ∧
      (G.deleteEdges {s(u, v)}).lineGraph.Colorable d) →
    ∃ C : (boundaryGraph G d part).lineGraph.Coloring (Fin d), ∀ (i : Fin k) (c : Fin d),
      Even (Finset.univ.filter (fun v : Fin n => part v = some i ∧
        c ∉ Set.range (incidentColor (boundaryGraph G d part) C (.inl v)))).card

end Overfull
