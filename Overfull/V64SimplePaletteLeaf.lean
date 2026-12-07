import Overfull.PaletteTheorem
import Overfull.V64OneStepSplit
import Overfull.V64PaletteGluing

/-! Applying the verified simple palette theorem to a simple physical
group, with its own finite color set. -/

namespace Overfull.V64.Marking

open Finset
open scoped Classical

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]

def columnMissing (S : CoreShape V) (P : V → Finset I) (ε : ℝ) : Prop :=
  match S with
  | .ordinary => ∀ i, (Fintype.card V - (univ.filter (fun x => i ∈ P x)).card:ℕ) ≤ ε*S.size
  | .bipartite A B => ∀ i, (A.card - (A.filter (fun x => i ∈ P x)).card:ℕ) ≤ ε*S.size ∧
      (B.card - (B.filter (fun x => i ∈ P x)).card:ℕ) ≤ ε*S.size

omit [Fintype V] in
theorem simple_bundle_size (G : Multigraph V E) (simple : G.MultiplicityLE 1) (e : Sym2 V) :
    (G.bundle e).card ≤ 1 := by
  induction e using Sym2.inductionOn with
  | _ x y => simpa only [G.bundle_mk, Multigraph.multiplicity] using simple x y

theorem simple_degree_eq (G : Multigraph V E) (simple : G.MultiplicityLE 1) (x : V) :
    G.degree x = G.bundleSupport.degree x := by
  rw [G.degree_by_bundle, ← SimpleGraph.card_incidenceFinset_eq_degree]
  have one (e : Sym2 V) (he : e ∈ G.bundleSupport.incidenceFinset x) : (G.bundle e).card = 1 := by
    have pos := card_pos.mpr ((G.edge_mem_bundleSupport e).mp (SimpleGraph.mem_incidenceFinset.mp he).1)
    exact le_antisymm (simple_bundle_size G simple e) pos
  rw [sum_congr rfl one]
  simp

omit [Fintype V] in
theorem goodBundleGraph_one (G : Multigraph V E) (simple : G.MultiplicityLE 1) :
    goodBundleGraph G 1 = G.bundleSupport := by
  apply SimpleGraph.edgeSet_injective
  ext e
  rw [goodBundleGraph, SimpleGraph.edgeSet_fromEdgeSet, G.edge_mem_bundleSupport]
  change (goodCount 1 (G.bundle e).card ∧ _) ↔ _
  simp only [goodCount, ite_true]
  constructor
  · intro h
    exact card_pos.mp (by omega)
  · intro h
    have pos := card_pos.mpr h
    have cap := simple_bundle_size G simple e
    exact ⟨by omega, G.bundleSupport.not_isDiag_of_mem_edgeSet ((G.edge_mem_bundleSupport _).mpr h)⟩

omit [Fintype V] in
theorem empty_palette_supply (G : Multigraph V E) (P : V → Finset I)
    (empty : Fintype.card I = 0) (rows : ∀ x, (P x).card = G.degree x) : PaletteSupply G P := by
  have none (e : E) : False := by
    let x := (G.ends e).1
    have hi : e ∈ G.incidentEdges x := G.mem_incidentEdges.mpr (Or.inl rfl)
    have pos : 0 < G.degree x := card_pos.mpr ⟨e,hi⟩
    have cap := (P x).card_le_univ
    rw [rows, empty] at cap
    omega
  exact ⟨fun e => (none e).elim, fun _ e => (none e).elim, fun _ e => (none e).elim⟩

theorem simple_leaf_uniform (β : ℝ) (bp : 0 < β) (L : ℕ) (odd : Odd L) (long : 3 ≤ L) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, 0 < N ∧
      ∀ (n : ℕ) (E I : Type) [Fintype E] [Fintype I] (G : Multigraph (Fin n) E) (P : Fin n → Finset I)
      (S : CoreShape (Fin n)) (_ : G.MultiplicityLE 1) (_ : S.fits G.bundleSupport) (_ : N ≤ S.size)
      (_ : ∀ x y, S.admissible x y → β*(S.size:ℝ)^(L-1) ≤ (G.bundleSupport.finsetWalkLength L x y).card)
      (_ : ∀ x, (P x).card = G.degree x) (_ : ∀ x, (Fintype.card I-(P x).card:ℕ) ≤ η*S.size)
      (_ : balancedColumns P S) (_ : columnMissing S P η), PaletteSupply G P := by
  obtain ⟨η, hp, N, np, run⟩ := Overfull.prescribed_palette_theorem β bp L odd long
  refine ⟨η,hp,N,np,fun n E I _ _ G P S simple fits large walks rows small balanced missing => ?_⟩
  by_cases empty : Fintype.card I = 0
  · exact empty_palette_supply G P empty rows
  let e := Fintype.equivFin I
  let Q (x : Fin n) := (P x).map e.toEmbedding
  have memQ (x : Fin n) (c : Fin (Fintype.card I)) : c ∈ Q x ↔ e.symm c ∈ P x := by
    simp [Q]
  have col (T : Finset (Fin n)) (c : Fin (Fintype.card I)) :
      CoreShape.requests Q T c = (T.filter (fun x => e.symm c ∈ P x)).card := by
    unfold CoreShape.requests
    simp only [memQ]
  have columns : S.columnConditions Q η := by
    cases S with
    | ordinary =>
      intro c
      rw [col]
      exact ⟨balanced _, missing _⟩
    | bipartite A B =>
      intro c
      rw [col, col]
      exact ⟨balanced _, missing _⟩
  obtain ⟨f, realizes⟩ := run n (Fintype.card I) G.bundleSupport S Q
    ⟨Nat.pos_of_ne_zero empty, fits, large, walks,
      fun x => (Finset.card_map _).trans ((rows x).trans (simple_degree_eq G simple x)),
      fun x => by simpa [Q] using small x, columns⟩
  let c : G.bundleSupport.lineGraph.Coloring I := SimpleGraph.Coloring.mk
    (fun z => e.symm (f z)) (fun adj eq => f.valid adj (e.symm.injective eq))
  apply supply_of_simple_support G P simple c
  intro x i
  have r := realizes x (e i)
  change e i ∈ Q x ↔ _ at r
  rw [memQ, e.symm_apply_apply] at r
  apply r.trans
  constructor
  · rintro ⟨z, hx, eq⟩
    exact ⟨z, hx, e.symm_apply_eq.mpr eq⟩
  · rintro ⟨z,hx,eq⟩
    exact ⟨z,hx,e.symm_apply_eq.mp eq⟩

end Overfull.V64.Marking
