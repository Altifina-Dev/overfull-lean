import Overfull.V64CoreProjection
import Overfull.V64SharpBundleCover

/-! Lemma 3.1 in the terms of the manuscript. The vertex set is partitioned
into an exceptional set `U`, ordinary cores and bipartite cores. The
partition is recorded by class functions on the vertices: `part v = none`
on `U` and `part v = some i` on core `i`; a core with `bip i = true` is
bipartite and its two specified parts are the fibers of `side`. -/

namespace Overfull.V64

open Finset
open scoped Classical

/-- Class functions of a partition into an exceptional set and `k` cores. -/
structure CoreLabels (V : Type*) (k : ℕ) where
  part : V → Option (Fin k)
  bip : Fin k → Bool
  side : V → Bool

namespace CoreLabels

variable {V E : Type*} {k : ℕ} (c : CoreLabels V k)

/-- The two vertices form a pair of the graph `H_V` of core `i`: both lie
in the core and, if it is bipartite, in different parts. With `x = y` in
an ordinary core this also describes the admissible coincident endpoints. -/
def Linked (i : Fin k) (x y : V) : Prop :=
  c.part x = some i ∧ c.part y = some i ∧ (c.bip i = true → c.side x ≠ c.side y)

theorem Linked.symm {i : Fin k} {x y : V} (h : c.Linked i x y) : c.Linked i y x :=
  ⟨h.2.1,h.1,fun b => (h.2.2 b).symm⟩

/-- The pairs of multiplicity at least `θ` in the graph `H_V` of core `i`. -/
def heavyGraph [Fintype E] (G : Multigraph V E) (θ : ℝ) (i : Fin k) : SimpleGraph V where
  Adj x y := x ≠ y ∧ c.Linked i x y ∧ θ ≤ (G.multiplicity x y : ℝ)
  symm := ⟨fun x y h => ⟨h.1.symm,Linked.symm c h.2.1,by
    rw [SharpExpansion.swap_multiplicity]
    exact h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end CoreLabels

variable {V E : Type*} [Fintype V] [Fintype E]

/-- The conclusion of Lemma 3.1 for the triple `(b, ρ, L)` and tolerance `ξ`.
The four numbered properties of the manuscript are, in order,
`exceptional_size` with `degree`; `count` with `count_four`; `size`; and `walks`. -/
structure CoreSystem (G : Multigraph V E) (D r : ℕ) (ξ b ρ : ℝ) (L k : ℕ)
    extends CoreLabels V k where
  /-- Vertices of an ordinary core are placed on the positive side. -/
  ordinary_side : ∀ v i, part v = some i → bip i = false → side v = true
  exceptional_size : ((univ.filter fun v => part v = none).card : ℝ) ≤ ξ * Fintype.card V
  degree : ∀ v i, part v = some i → (D : ℝ) - r * ξ * Fintype.card V ≤
    ∑ u ∈ univ.filter (toCoreLabels.Linked i v), (G.multiplicity v u : ℝ)
  count : k ≤ 5
  count_four : (Fintype.card V : ℝ) ≤ 9 * ((D : ℝ) / r) / 2 → k ≤ 4
  size : ∀ i s, (bip i = true ∨ s = true) →
    (D : ℝ) / r - ξ * Fintype.card V ≤ (univ.filter fun v => part v = some i ∧ side v = s).card ∧
    (Fintype.card V : ℝ) / 6 < (univ.filter fun v => part v = some i ∧ side v = s).card
  walks : ∀ i u v, toCoreLabels.Linked i u v → b * (Fintype.card V : ℝ)^(L-1) ≤
    ((toCoreLabels.heavyGraph G (ρ * r) i).finsetWalkLength L u v).card

/-- Walks map injectively along an injective graph homomorphism. -/
theorem walkCount_le_of_injective {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] {G : SimpleGraph A} {H : SimpleGraph B} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (f : G →g H) (inj : Function.Injective f) (n : ℕ) (u v : A) :
    (G.finsetWalkLength n u v).card ≤ (H.finsetWalkLength n (f u) (f v)).card := by
  rw [← G.card_set_walk_length_eq,← H.card_set_walk_length_eq]
  let g (p : {p : G.Walk u v // p.length = n}) : {p : H.Walk (f u) (f v) // p.length = n} :=
    ⟨p.val.map f,(p.val.length_map f).trans p.property⟩
  apply Fintype.card_le_of_injective g
  intro p q eq
  apply Subtype.ext
  exact SimpleGraph.Walk.map_injective_of_injective inj u v (congrArg Subtype.val eq)

end Overfull.V64
