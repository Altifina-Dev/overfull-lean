import Overfull.V64CrossingsColoring
import Overfull.V64CrossingsPathPairing

/-! The pairing `ℳ` of the odd labels by the paths of the forest record `T₀`
(TeX lines 2345–2353). The degree of a label in the forest of `T₀` is the
number of entries of `T₀` at that label, and it has parity `p_j`, so the
labels of odd degree are the odd labels. The decomposition of a forest into
paths that pair its vertices of odd degree is `forestPathPairing`. -/

namespace Overfull.V64.Crossings

universe u

open Finset
open scoped Classical

variable {V E ι : Type*} {L : Type u}

/-- The degree of a label in the forest of a record avoiding `W` is the
number of entries of the record at that label. -/
theorem card_entries_eq_degree [Fintype L] {T : Finset (Cat V L)} (hT : T ⊆ fCats V)
    (lab : V → L) (j : L) :
    (T.filter (catInCut lab {j})).card = (recordGraph T).degree j := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  apply card_bij fun w _ => (Sum.inr s(j,w) : Cat V L)
  · intro w hw
    have adj := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    obtain ⟨mem,ne⟩ := (SimpleGraph.fromEdgeSet_adj _).mp adj
    refine mem_filter.mpr ⟨mem,j,w,rfl,fun both => ?_⟩
    exact ne (mem_singleton.mp (both.mp (mem_singleton_self j))).symm
  · intro w _ w' _ eq
    exact Sym2.congr_right.mp (Sum.inr.inj eq)
  · intro A hA
    obtain ⟨hmem,cut⟩ := mem_filter.mp hA
    obtain ⟨s,_,hs⟩ := mem_fCats.mp (hT hmem)
    rw [hs] at cut hmem
    obtain ⟨a,b,eq,nb⟩ := cut
    rw [eq] at hmem
    by_cases ha : a = j
    · have hb : j ≠ b := by
        intro hb
        apply nb
        rw [ha,← hb]
      refine ⟨b,(SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨?_,hb⟩),?_⟩
      · rw [← ha]
        exact hmem
      · rw [hs,eq,ha]
    · have hb : b = j := by
        by_contra hb
        exact nb ⟨fun h => (ha (mem_singleton.mp h)).elim,
          fun h => (hb (mem_singleton.mp h)).elim⟩
      refine ⟨a,(SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨?_,fun eq' => ha eq'.symm⟩),?_⟩
      · rw [← hb,Sym2.eq_swap]
        exact hmem
      · rw [hs,eq,← hb,Sym2.eq_swap]

/-- The pairing `ℳ` (lines 2345–2353). The forest of `T₀` has paths `P`,
from `P.1` to `P.2.1 ≠ P.1`, such that every entry of `T₀` lies on exactly
one of them, every odd label is an end of exactly one of them, and the two
ends of every path are odd labels: "the paths pair the odd labels". The
pairs `(P.1, P.2.1)` form `ℳ`; it is empty when there are no odd labels. -/
theorem CrossingColoring.exists_pairing [Fintype E] [Fintype L] [Fintype ι]
    {G : Multigraph V E} {lab : V → L} {W : Finset V} {D : ℕ} {β a : ℝ} {M : ι → Finset E}
    {p : ι → ℝ} {pj : L → ℕ} {R : Finset ι} {keep : ι → Finset E} {T₀ : Finset (Cat V L)}
    {recOf : Fin D → Option (Finset (Cat V L))} {cls : Fin D → Finset E}
    (h : CrossingColoring G lab W D β a M p pj R keep T₀ recOf cls) :
    ∃ paths : List (Σ x y : L, (recordGraph T₀).Walk x y),
      (∀ P ∈ paths, P.2.2.IsPath ∧ P.1 ≠ P.2.1) ∧
      (∀ s, Sum.inr s ∈ T₀ → ∃! P, P ∈ paths ∧ s ∈ P.2.2.edges) ∧
      (∀ j, pj j = 1 → ∃! P, P ∈ paths ∧ (j = P.1 ∨ j = P.2.1)) ∧
      ∀ P ∈ paths, pj P.1 = 1 ∧ pj P.2.1 = 1 := by
  have odd : ∀ j, Odd ((recordGraph T₀).degree j) ↔ pj j = 1 := by
    intro j
    rw [Nat.odd_iff,← card_entries_eq_degree h.forest lab j,h.forest_parity j]
  obtain ⟨paths,isPaths,cover,ends,oddEnds⟩ :=
    forestPathPairing L (recordGraph T₀) h.forest_acyclic
  refine ⟨paths,isPaths,?_,fun j hj => ends j ((odd j).mpr hj),
    fun P hP => ⟨(odd _).mp (oddEnds P hP).1,(odd _).mp (oddEnds P hP).2⟩⟩
  intro s hs
  apply cover
  obtain ⟨s',diag,eq⟩ := mem_fCats.mp (h.forest hs)
  have same : s = s' := Sum.inr.inj eq
  rw [← same] at diag
  unfold recordGraph
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  exact ⟨hs,diag⟩

end Overfull.V64.Crossings
