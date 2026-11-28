import Overfull.Assembly
import Overfull.ResidualPalette

/-! Returning to an actual graph after removing an embedded core, as in
the last step of the proof of Theorem 1.3. -/

namespace Overfull

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def withoutCore (inc : H.Copy G) : SimpleGraph V :=
  G.deleteEdges (Set.range fun e : H.edgeSet => (inc.toLineGraphEmbedding e).val)

open scoped Classical in
/-- A coloring of the remaining graph and a coloring using precisely its
missing colors on the removed copy give a coloring of the original graph. -/
theorem return_to_core [Fintype V] (inc : H.Copy G) {d : ℕ}
    (outside : (withoutCore inc).lineGraph.Coloring (Fin d))
    (inside : H.lineGraph.Coloring (Fin d))
    (palette : Realizes H (fun u => (missingColors (withoutCore inc) outside (inc u) : Set (Fin d))) inside) :
    G.lineGraph.Colorable d := by
  classical
  let belongs (e : G.edgeSet) := ∃ a : H.edgeSet, inc.toLineGraphEmbedding a = e
  let rest (e : G.edgeSet) (hn : ¬ belongs e) : (withoutCore inc).edgeSet := by
    refine ⟨e.val, ?_⟩
    rw [withoutCore, G.edgeSet_deleteEdges]
    exact ⟨e.property, fun ⟨a, ha⟩ => hn ⟨a, Subtype.ext ha⟩⟩
  have mixed (a : H.edgeSet) (b : (withoutCore inc).edgeSet) (v : V)
      (ha : v ∈ (inc.toLineGraphEmbedding a).val) (hb : v ∈ b.val) :
      inside a ≠ outside b := by
    change v ∈ a.val.map inc at ha
    obtain ⟨u, hu, rfl⟩ := Sym2.mem_map.mp ha
    have hp := (palette u (inside a)).mpr ⟨a, hu, rfl⟩
    have missing := (mem_missingColors _ outside _ _).mp hp
    intro eq
    exact missing ⟨⟨b.val, b.property, hb⟩, eq.symm⟩
  let color (e : G.edgeSet) := if h : belongs e then inside h.choose else outside (rest e h)
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro a b hab
  obtain ⟨hne, v, va, vb⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hab
  by_cases ha : belongs a <;> by_cases hb : belongs b
  · simp only [color, ha, hb, ↓reduceDIte]
    apply inside.valid
    apply inc.toLineGraphEmbedding.map_rel_iff.mp
    simpa only [ha.choose_spec, hb.choose_spec] using hab
  · simp only [color, ha, hb, ↓reduceDIte]
    exact mixed ha.choose (rest b hb) v (ha.choose_spec.symm ▸ va) vb
  · simp only [color, ha, hb, ↓reduceDIte]
    exact (mixed hb.choose (rest a ha) v (hb.choose_spec.symm ▸ vb) va).symm
  · simp only [color, ha, hb, ↓reduceDIte]
    exact outside.valid (SimpleGraph.lineGraph_adj_iff_exists.mpr
      ⟨fun hh => hne (Subtype.ext (congrArg (fun e : (withoutCore inc).edgeSet => e.val) hh)),
        v, va, vb⟩)

end Overfull
