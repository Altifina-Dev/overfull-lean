import Overfull.V64TightContraction

/-! Edge-critical multigraphs in the critical-density corollary. Connectedness
is expressed by a crossing copy on every proper nonempty vertex shore. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} (G : Overfull.V64.Multigraph V E) [Fintype V] [Fintype E]

def Connected : Prop :=
  Nonempty V ∧ ∀ X : Finset V, X.Nonempty → X ≠ univ → ∃ e, G.Crosses X e

def Critical (d : ℕ) : Prop :=
  G.Connected ∧ G.maxDegree = d ∧ ¬ G.Colorable d ∧
    ∀ e : E, (G.onEdges (univ.erase e)).Colorable d

theorem deficiency_eq {d : ℕ} (bound : ∀ v, G.degree v ≤ d) :
    G.deficiency d = G.order * d - 2 * Fintype.card E := by
  rw [deficiency, Finset.sum_tsub_distrib _ (fun v _ => bound v), G.sum_degree]
  simp [order]

omit [Fintype V] in
theorem inducedEdgeCount_onEdges (F : Finset E) (X : Finset V) :
    (G.onEdges F).inducedEdgeCount X = (F ∩ G.inducedEdges X).card := by
  classical
  let equiv : ((G.onEdges F).inducedEdges X) ≃ (F ∩ G.inducedEdges X : Finset E) :=
    { toFun := fun e => ⟨e.val.val, mem_inter.mpr ⟨e.val.property,
        G.mem_inducedEdges.mpr ((G.onEdges F).mem_inducedEdges.mp e.property)⟩⟩
      invFun := fun e => ⟨⟨e.val,(mem_inter.mp e.property).1⟩,
        (G.onEdges F).mem_inducedEdges.mpr (G.mem_inducedEdges.mp (mem_inter.mp e.property).2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [inducedEdgeCount, Fintype.card_coe] using Fintype.card_congr equiv

omit [Fintype V] in
theorem inducedEdgeCount_erase_edge (e : E) (X : Finset V) :
    (G.onEdges (univ.erase e)).inducedEdgeCount X = ((G.inducedEdges X).erase e).card := by
  rw [G.inducedEdgeCount_onEdges]
  congr 1
  ext f
  simp

omit [Fintype V] [Fintype E] in
theorem colorable_onEdges_mono {F F' : Finset E} {d : ℕ} (sub : F ⊆ F')
    (h : (G.onEdges F').Colorable d) : (G.onEdges F).Colorable d := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun e => c ⟨e.val,sub e.property⟩, ?_⟩
  intro v e f he hf same
  have eq := @hc v ⟨e.val,sub e.property⟩ ⟨f.val,sub f.property⟩ he hf same
  exact Subtype.ext (congrArg (fun x : F' => x.val) eq)

omit [Fintype V] [Fintype E] in
private theorem nonempty_edge_of_not_colorable {d : ℕ} (h : ¬ G.Colorable d) : Nonempty E := by
  by_contra empty
  exact h ⟨fun e => (empty ⟨e⟩).elim, by
    intro v e
    exact (empty ⟨e⟩).elim⟩

/-- In a connected edge-critical graph any noncolorable subgraph spans and
contains every labeled edge, including parallel copies. -/
theorem Critical.subgraph_eq_top {d : ℕ} (critical : G.Critical d)
    {S : Finset V × Finset E} (bad : G.NoncolorableSubgraph d S) : S = (univ, univ) := by
  classical
  obtain ⟨connected, _, notColorable, deletion⟩ := critical
  have allEdges : S.2 = univ := by
    apply eq_univ_iff_forall.mpr
    intro e
    by_contra missing
    have sub : S.2 ⊆ univ.erase e := fun f hf =>
      mem_erase.mpr ⟨fun same => missing (same ▸ hf), mem_univ _⟩
    exact bad.2 (G.colorable_onEdges_mono sub (deletion e))
  have internal (e : E) : e ∈ G.inducedEdges S.1 :=
    bad.1 (allEdges ▸ mem_univ e)
  obtain ⟨e⟩ := G.nonempty_edge_of_not_colorable notColorable
  have nonempty : S.1.Nonempty := ⟨_, (G.mem_inducedEdges.mp (internal e)).1⟩
  have allVertices : S.1 = univ := by
    by_contra proper
    obtain ⟨f, cross⟩ := connected.2 S.1 nonempty proper
    exact cross.2 (internal f)
  exact Prod.ext allVertices allEdges

/-- The overfull side of the critical-density corollary needs no degree
threshold or structural theorem. -/
theorem Critical.just_overfull {d : ℕ} (critical : G.Critical d) (over : ¬ G.NoOverfull d) :
    Odd G.order ∧ Fintype.card E = d * (G.order / 2) + 1 ∧ G.deficiency d = d - 2 := by
  classical
  obtain ⟨X, odd, exceeds⟩ : ∃ X : Finset V, Odd X.card ∧
      d * (X.card - 1) < 2 * G.inducedEdgeCount X := by
    simpa [NoOverfull, not_forall] using over
  have allVertices : X = univ := by
    by_contra proper
    obtain ⟨s, hs⟩ := odd
    have nonempty := card_pos.mp (show 0 < X.card by omega)
    obtain ⟨e, crossing⟩ := critical.1.2 X nonempty proper
    have capacity := (G.onEdges (univ.erase e)).noOverfull_of_colorable (critical.2.2.2 e) X
      (show Odd X.card from ⟨s,hs⟩)
    rw [G.inducedEdgeCount_erase_edge, erase_eq_of_notMem crossing.2] at capacity
    exact exceeds.not_ge capacity
  subst X
  have oddOrder : Odd G.order := by simpa [order] using odd
  obtain ⟨s, hs⟩ := oddOrder
  have half : G.order / 2 = s := by omega
  have minus : (univ : Finset V).card - 1 = 2*s := by
    rw [card_univ]
    change G.order - 1 = 2*s
    omega
  rw [minus, G.inducedEdgeCount_univ] at exceeds
  have lower : d * s < Fintype.card E := by
    have same : d * (2*s) = 2*(d*s) := by ac_rfl
    omega
  obtain ⟨e⟩ := G.nonempty_edge_of_not_colorable critical.2.2.1
  have cap := (G.onEdges (univ.erase e)).inducedEdgeCount_le_of_colorable
    (critical.2.2.2 e) (univ : Finset V)
  have all : G.inducedEdges univ = univ := by ext f; simp
  rw [G.inducedEdgeCount_erase_edge, all, card_erase_of_mem (mem_univ e), card_univ, card_univ] at cap
  change Fintype.card E - 1 ≤ d * (G.order / 2) at cap
  rw [half] at cap
  have size : Fintype.card E = d*s+1 := by omega
  refine ⟨⟨s,hs⟩, by rw [size,half], ?_⟩
  rw [G.deficiency_eq (fun v => (G.degree_le_maxDegree v).trans_eq critical.2.1), size, hs]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  have commute : 2 * s * d = 2 * (d*s) := by ac_rfl
  omega

/-- Apply the four-block classification to the entire edge-critical graph. -/
theorem Critical.tight_petersen {d : ℕ} (critical : G.Critical d) (structureG : G.GeneralStructure d) :
    G.Tight d univ ∧ G.deficiency d = d ∧
      ∃ X : Fin 4 → Finset V, G.TightFamily d X ∧
        G.DescribedObstruction d X (univ, univ) := by
  obtain ⟨⟨X, family⟩, classify⟩ := structureG
  obtain ⟨S, minimal⟩ := G.exists_minimalObstruction critical.2.2.1
  have eq := critical.subgraph_eq_top G minimal.1
  subst S
  have desc := (classify X family (univ, univ)).mp minimal
  have tight : G.Tight d univ := desc.2.1
  refine ⟨tight, ?_, X, family, desc⟩
  let _ : Nonempty V := critical.1.1
  have full := tight.2
  rw [G.inducedEdgeCount_univ, card_univ] at full
  rw [G.deficiency_eq (fun v => (G.degree_le_maxDegree v).trans_eq critical.2.1), full]
  change (Fintype.card V)*d - d*((Fintype.card V)-1) = d
  have pos := Fintype.card_pos (α := V)
  have succ : Fintype.card V = (Fintype.card V - 1) + 1 := by omega
  calc
    Fintype.card V * d - d * (Fintype.card V - 1) =
        ((Fintype.card V - 1)+1)*d - d*(Fintype.card V - 1) := by
      rw [← succ]
    _ = d := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (Fintype.card V - 1) d]
      omega

end Overfull.V64.Multigraph
