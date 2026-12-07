import Overfull.V64BoundaryMiddle
import Overfull.V64BoundaryCompletionTightSets
import Overfull.V64BoundaryCompletionQuotientEulerian

/-! The augmented quotient `Q` of the proof of Theorem 4.1 for the choices
recorded in `BoundaryData` (TeX lines 2433–2452). The crossing subgraph of
`J*` in the final assignment, the recipients of its vertices, the copies of
`G` that its copies come from, and the pairs of `ℳ` given by the paths of
the forest `T₀` satisfy the hypotheses under which the completion of the
proof is formalized. In particular `Q` is Eulerian. -/

namespace Overfull.V64

open Finset ContractCircuit
open scoped Classical

namespace BoundaryData

variable {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E} {k : ℕ}
  {part : V → Option (Fin k)} {a : ℝ} {D : ℕ} (S : BoundaryData G part a D)

/-- The crossing copies of `J*` in the final assignment. -/
noncomputable def crossing : Finset ↥(G.boundaryCopies part) :=
  univ.filter (Crossings.Crossing (G.detachedBoundary part a D) S.final)

/-- The crossing subgraph of `J*`. -/
noncomputable def crossingGraph :
    Multigraph (G.DetachedBoundaryVertex part a D) ↥S.crossing :=
  (G.detachedBoundary part a D).onEdges S.crossing

/-- The label of a vertex of `G` in the final assignment. -/
noncomputable def assignV (v : V) : G.CombinedLabel part a D := S.final (Sum.inl v)

/-- The copy of `G` that a crossing copy of `J*` comes from. -/
def edgeOf (f : ↥S.crossing) : E := f.val.val

theorem edgeOf_injective : Function.Injective S.edgeOf :=
  fun _ _ eq => Subtype.ext (Subtype.ext eq)

/-- A crossing copy joins in `G` the recipients of its two ends. -/
theorem crossingGraph_joins (f : ↥S.crossing) :
    G.Joins (G.boundaryRecipient part a D (S.crossingGraph.ends f).1)
      (G.boundaryRecipient part a D (S.crossingGraph.ends f).2) (S.edgeOf f) := by
  have ends := G.detachedBoundary_recipient_ends part a D f.val
  exact Or.inl (Prod.ext ends.1.symm ends.2.symm)

theorem crossingGraph_crossing (f : ↥S.crossing) :
    S.final (S.crossingGraph.ends f).1 ≠ S.final (S.crossingGraph.ends f).2 :=
  (mem_filter.mp f.property).2

variable {S} {r : ℕ}

/-- The crossing copies are those whose two ends have different labels in
the final assignment. -/
theorem mem_crossing {e : ↥(G.boundaryCopies part)} : e ∈ S.crossing ↔
    S.final ((G.detachedBoundary part a D).ends e).1 ≠
      S.final ((G.detachedBoundary part a D).ends e).2 := by
  unfold crossing
  rw [mem_filter]
  exact and_iff_right (mem_univ _)

/-- The required pairs name vertices of `U`. -/
theorem Valid.named (h : S.Valid r) :
    ∀ z ∈ S.ℬ, G.detachedBoundaryLabel part a D z.1 = none :=
  fun _ hz => (((G.detachedBoundary part a D).mem_heavyVertices
    (G.detachedBoundaryLabel part a D) a D S.main).mp (h.selection.named hz).1).1

/-- Every vertex of `J*` has the final label of its original recipient. -/
theorem Valid.final_recipient (h : S.Valid r) (w : G.DetachedBoundaryVertex part a D) :
    S.final w = S.assignV (G.boundaryRecipient part a D w) :=
  G.moved_recipient part a D S.main S.ℬ h.named w

/-- The vertices of `V_i` keep the combined label of `i`. -/
theorem Valid.assignV_core (h : S.Valid r) {v : V} {i : Fin k} (hv : part v = some i) :
    S.assignV v = (G.detachedBoundary part a D).combinedLabel
      (G.detachedBoundaryLabel part a D) a D i := by
  have free : ∀ c, ((Sum.inl v : G.DetachedBoundaryVertex part a D),c) ∉ S.ℬ := by
    intro c mem
    have none := h.named _ mem
    have some : G.detachedBoundaryLabel part a D (Sum.inl v) = some i := hv
    exact Option.some_ne_none i (some.symm.trans none)
  unfold assignV final
  rw [Crossings.moved_of_not free]
  exact (G.detachedBoundary part a D).assigned_of_label (G.detachedBoundaryLabel part a D)
    a D S.main (v := Sum.inl v) hv

/-- Every copy of `G` whose ends have different final labels is a crossing
copy of `J*`: "the set-aside edges were internal and detachment preserved
the recipient labels". -/
theorem Valid.allCrossing (h : S.Valid r) (e : E)
    (ne : S.assignV (G.ends e).1 ≠ S.assignV (G.ends e).2) :
    ∃ f : ↥S.crossing, S.edgeOf f = e := by
  have boundary : e ∈ G.boundaryCopies part := by
    rw [G.mem_boundaryCopies part]
    rintro ⟨i,h1,h2⟩
    exact ne ((h.assignV_core h1).trans (h.assignV_core h2).symm)
  have ends := G.detachedBoundary_recipient_ends part a D ⟨e,boundary⟩
  have cross : Crossings.Crossing (G.detachedBoundary part a D) S.final ⟨e,boundary⟩ := by
    unfold Crossings.Crossing
    rw [h.final_recipient,h.final_recipient,ends.1,ends.2]
    exact ne
  exact ⟨⟨⟨e,boundary⟩,mem_filter.mpr ⟨mem_univ _,cross⟩⟩,rfl⟩

section Pairs

variable (paths : List (Σ x y : G.CombinedLabel part a D,
  (Crossings.recordGraph S.T₀).Walk x y))

/-- The auxiliary types: the paths of the forest `T₀` that pair the odd
labels. -/
abbrev PairType : Type := ↥paths.toFinset

/-- The two odd labels paired by a path. -/
def pairOf (t : PairType paths) : G.CombinedLabel part a D × G.CombinedLabel part a D :=
  (t.val.1,t.val.2.1)

variable {paths}

/-- The auxiliary vertices are assigned to distinct labels. -/
theorem auxInj (distinct : ∀ P ∈ paths, P.1 ≠ P.2.1)
    (oddEnd : ∀ j, S.parity j = 1 → ∃! P, P ∈ paths ∧ (j = P.1 ∨ j = P.2.1))
    (ends : ∀ P ∈ paths, S.parity P.1 = 1 ∧ S.parity P.2.1 = 1) :
    Function.Injective fun x : PairType paths × Bool =>
      augmentLabel S.final (pairOf paths) (.inr x) := by
  rintro ⟨t,b⟩ ⟨t',b'⟩ eq
  have mem := List.mem_toFinset.mp t.property
  have mem' := List.mem_toFinset.mp t'.property
  have same : t = t' := by
    cases b <;> cases b'
    · obtain ⟨P,_,uniq⟩ := oddEnd _ (ends t.val mem).1
      exact Subtype.ext ((uniq t.val ⟨mem,Or.inl rfl⟩).trans
        (uniq t'.val ⟨mem',Or.inl eq⟩).symm)
    · obtain ⟨P,_,uniq⟩ := oddEnd _ (ends t.val mem).1
      exact Subtype.ext ((uniq t.val ⟨mem,Or.inl rfl⟩).trans
        (uniq t'.val ⟨mem',Or.inr eq⟩).symm)
    · obtain ⟨P,_,uniq⟩ := oddEnd _ (ends t.val mem).2
      exact Subtype.ext ((uniq t.val ⟨mem,Or.inr rfl⟩).trans
        (uniq t'.val ⟨mem',Or.inl eq⟩).symm)
    · obtain ⟨P,_,uniq⟩ := oddEnd _ (ends t.val mem).2
      exact Subtype.ext ((uniq t.val ⟨mem,Or.inr rfl⟩).trans
        (uniq t'.val ⟨mem',Or.inr eq⟩).symm)
  subst same
  cases b <;> cases b'
  · rfl
  · exact (distinct t.val mem eq).elim
  · exact (distinct t.val mem eq.symm).elim
  · rfl

/-- A label carries an auxiliary vertex exactly when an odd number of
vertices of `G` is assigned to it. -/
theorem auxOdd (oddEnd : ∀ j, S.parity j = 1 → ∃! P, P ∈ paths ∧ (j = P.1 ∨ j = P.2.1))
    (ends : ∀ P ∈ paths, S.parity P.1 = 1 ∧ S.parity P.2.1 = 1)
    (j : G.CombinedLabel part a D) :
    (∃ x : PairType paths × Bool, augmentLabel S.final (pairOf paths) (.inr x) = j) ↔
      Odd (univ.filter fun v : V => S.assignV v = j).card := by
  have parity : S.parity j = 1 ↔ Odd (univ.filter fun v : V => S.assignV v = j).card := by
    unfold parity Crossings.labelParity
    exact Nat.odd_iff.symm
  rw [← parity]
  constructor
  · rintro ⟨⟨t,b⟩,eq⟩
    have mem := List.mem_toFinset.mp t.property
    cases b
    · rw [← eq]
      exact (ends t.val mem).1
    · rw [← eq]
      exact (ends t.val mem).2
  · intro odd
    obtain ⟨P,⟨mem,side⟩,_⟩ := oddEnd j odd
    rcases side with h | h
    · exact ⟨(⟨P,List.mem_toFinset.mpr mem⟩,false),h.symm⟩
    · exact ⟨(⟨P,List.mem_toFinset.mpr mem⟩,true),h.symm⟩

/-- The full augmented quotient `Q` is Eulerian (TeX lines 2470–2474). -/
theorem Valid.quotient_evenCuts (h : S.Valid r) (reg : G.Regular D)
    (distinct : ∀ P ∈ paths, P.1 ≠ P.2.1)
    (oddEnd : ∀ j, S.parity j = 1 → ∃! P, P ∈ paths ∧ (j = P.1 ∨ j = P.2.1))
    (ends : ∀ P ∈ paths, S.parity P.1 = 1 ∧ S.parity P.2.1 = 1) :
    EvenCuts (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) univ.val :=
  augmentedQuotient_evenCuts G reg S.assignV S.crossingGraph (G.boundaryRecipient part a D)
    S.final h.final_recipient S.edgeOf S.edgeOf_injective S.crossingGraph_joins
    S.crossingGraph_crossing h.allCrossing (pairOf paths) (auxInj distinct oddEnd ends)
    (auxOdd oddEnd ends)

end Pairs

end BoundaryData

end Overfull.V64
