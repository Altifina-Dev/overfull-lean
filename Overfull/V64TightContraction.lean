import Overfull.V64Obstructions

/-! A proper coloring descends through a partition into tight odd sets.
Surviving edges keep their original labels under contraction. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E W : Type*} (G : Overfull.V64.Multigraph V E) [Fintype E]

/-- Every color has exactly half the even part of the order in a tight odd set. -/
theorem card_colorClassEdges_of_tight {d : ℕ} {c : E → Fin d} (hc : G.Proper c)
    {X : Finset V} (tight : G.Tight d X) (i : Fin d) :
    (G.colorClassEdges c X i).card = X.card / 2 := by
  have cap := G.card_colorClassEdges_le hc X
  obtain ⟨⟨s, hs⟩, full⟩ := tight
  have half : 2 * (X.card / 2) = X.card - 1 := by omega
  have twice : 2 * G.inducedEdgeCount X = 2 * (d * (X.card / 2)) := by
    rw [full, ← half]
    ac_rfl
  by_contra neq
  have strict : (∑ j, (G.colorClassEdges c X j).card) < ∑ _j : Fin d, X.card / 2 :=
    sum_lt_sum (fun j _ => cap j) ⟨i, mem_univ _, lt_of_le_of_ne (cap i) neq⟩
  rw [← G.inducedEdgeCount_eq_sum c X] at strict
  have small : G.inducedEdgeCount X < d * (X.card / 2) := by simpa using strict
  omega

theorem card_uncovered_of_tight {d : ℕ} {c : E → Fin d} (hc : G.Proper c)
    {X : Finset V} (tight : G.Tight d X) (i : Fin d) :
    (X \ G.coveredVertices c X i).card = 1 := by
  classical
  rw [card_sdiff_of_subset (G.coveredVertices_subset c X i), G.card_coveredVertices hc,
    G.card_colorClassEdges_of_tight hc tight]
  obtain ⟨s, hs⟩ := tight.1
  omega

/-- A crossing copy has an endpoint inside and is not an internal copy. -/
def Crosses (X : Finset V) (e : E) : Prop :=
  (∃ v ∈ X, G.Incident v e) ∧ e ∉ G.inducedEdges X

private theorem outside_covered_of_crosses {C : Type*} {c : E → C} (hc : G.Proper c)
    {X : Finset V} {e : E} (hx : G.Crosses X e) {v : V} (incident : G.Incident v e) :
    v ∉ G.coveredVertices c X (c e) := by
  classical
  intro covered
  obtain ⟨f, hf, hfv⟩ := mem_biUnion.mp covered
  obtain ⟨internal, same⟩ := G.mem_colorClassEdges.mp hf
  have equal := hc (G.mem_endVertices.mp hfv) incident same
  exact hx.2 (equal ▸ internal)

/-- At most one copy of each color crosses the boundary of a tight odd set. -/
theorem eq_of_tight_crossings {d : ℕ} {c : E → Fin d} (hc : G.Proper c)
    {X : Finset V} (tight : G.Tight d X) {e f : E}
    (he : G.Crosses X e) (hf : G.Crosses X f) (same : c e = c f) : e = f := by
  classical
  obtain ⟨u, hu, hue⟩ := he.1
  obtain ⟨v, hv, hvf⟩ := hf.1
  have one := (G.card_uncovered_of_tight hc tight (c e)).le
  have uin : u ∈ X \ G.coveredVertices c X (c e) :=
    mem_sdiff.mpr ⟨hu, G.outside_covered_of_crosses hc he hue⟩
  have vin : v ∈ X \ G.coveredVertices c X (c e) := by
    rw [same]
    exact mem_sdiff.mpr ⟨hv, G.outside_covered_of_crosses hc hf hvf⟩
  have eq := card_le_one_iff.mp one uin vin
  subst v
  exact hc hue hvf same

/-- Every vertex kept separately is an admissible singleton fiber. -/
theorem tight_singleton (d : ℕ) (v : V) : G.Tight d {v} := by
  classical
  have empty : G.inducedEdges {v} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hl, hr⟩ := G.mem_inducedEdges.mp he
    exact G.loopless e ((mem_singleton.mp hl).trans (mem_singleton.mp hr).symm)
  simp [Tight, inducedEdgeCount, empty]

/-- Edges that survive the identification of the fibers of `π`. -/
abbrev SurvivingEdge (π : V → W) :=
  {e : E // π (G.ends e).1 ≠ π (G.ends e).2}

def contract (π : V → W) : Overfull.V64.Multigraph W (G.SurvivingEdge π) where
  ends e := (π (G.ends e.val).1, π (G.ends e.val).2)
  loopless e := e.property

noncomputable def vertexFiber [Fintype V] (π : V → W) (w : W) : Finset V := by
  classical exact univ.filter fun v => π v = w

@[simp] theorem mem_vertexFiber [Fintype V] {π : V → W} {w : W} {v : V} :
    v ∈ vertexFiber π w ↔ π v = w := by
  classical simp [vertexFiber]

private theorem crosses_fiber_of_incident [Fintype V] {π : V → W} {w : W}
    {e : G.SurvivingEdge π} (incident : (G.contract π).Incident w e) :
    G.Crosses (vertexFiber π w) e.val := by
  constructor
  · rcases incident with h | h
    · exact ⟨_, mem_vertexFiber.mpr h.symm, Or.inl rfl⟩
    · exact ⟨_, mem_vertexFiber.mpr h.symm, Or.inr rfl⟩
  · intro internal
    obtain ⟨left, right⟩ := G.mem_inducedEdges.mp internal
    exact e.property ((mem_vertexFiber.mp left).trans (mem_vertexFiber.mp right).symm)

/-- The original assignment of colors is proper on all surviving copies. -/
theorem proper_contract [Fintype V] {d : ℕ} {c : E → Fin d} (hc : G.Proper c)
    (π : V → W) (tight : ∀ w, (vertexFiber π w).Nonempty → G.Tight d (vertexFiber π w)) :
    (G.contract π).Proper (fun e => c e.val) := by
  intro w e f he hf same
  have xe := G.crosses_fiber_of_incident he
  have xf := G.crosses_fiber_of_incident hf
  obtain ⟨v, hv, _⟩ := xe.1
  exact Subtype.ext (G.eq_of_tight_crossings hc (tight w ⟨v, hv⟩) xe xf same)

theorem colorable_contract [Fintype V] {d : ℕ} (h : G.Colorable d) (π : V → W)
    (tight : ∀ w, (vertexFiber π w).Nonempty → G.Tight d (vertexFiber π w)) :
    (G.contract π).Colorable d := by
  obtain ⟨c, hc⟩ := h
  exact ⟨fun e => c e.val, G.proper_contract hc π tight⟩

end Overfull.V64.Multigraph
