import Overfull.V64PaletteRelabel

/-! The prescribed-palette theorem for unbounded multiplicity, in
ordinary and bipartite graphs with arbitrary finite vertex and edge labels. -/

namespace Overfull.V64

open Finset Marking
open scoped Classical

/-- The tolerance and threshold precede the multiplicity, palette size,
vertices, and physical edge copies. The walk hypothesis is tested on
the simple graph of pairs of multiplicity at least ρr. -/
def MultigraphPrescribedPaletteTheorem : Prop :=
  ∀ b ρ : ℝ, 0 < b → b ≤ 1 → 0 < ρ → ρ ≤ 1 → ∀ L : ℕ, Odd L → 3 ≤ L →
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, 0 < N ∧
      ∀ (r d : ℕ), 0 < r → 0 < d → ∀ (V E : Type) [Fintype V] [Fintype E]
      (G : Multigraph V E) (P : V → Finset (Fin d)) (S : CoreShape V),
      G.MultiplicityLE r → S.fits G.bundleSupport → N ≤ S.size →
      walkDensity (heavyBundleGraph G (ρ*r)) S b L →
      (∀ x, (P x).card = G.degree x) → (∀ x, (d-(P x).card:ℕ) ≤ ε*r*S.size) →
      balancedColumns P S → columnMissing S P ε → PaletteRealization G P

theorem multigraph_prescribed_palette_theorem : MultigraphPrescribedPaletteTheorem := by
  intro b ρ bp _ ρp ρle L odd len
  obtain ⟨ε,εp,N,Np,run⟩ := multigraph_palette_fin b ρ bp ρp ρle L odd len
  refine ⟨ε,εp,N,Np,fun r d hr _ V E _ _ G P S cap fits large walks rows small bal miss => ?_⟩
  let e := Fintype.equivFin V
  let H := relabelVertices G e
  let Q := P ∘ e.symm
  let T := relabelShape S e
  have size : T.size = S.size := relabel_size S e
  have cap' : H.MultiplicityLE r := by
    intro x y
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    have eq := congrArg Finset.card (relabel_bundle G e x y)
    rw [Multigraph.bundle_mk, Multigraph.bundle_mk] at eq
    exact le_of_eq_of_le eq (cap x y)
  have walks' : walkDensity (heavyBundleGraph H (ρ*r)) T b L := by
    intro u v admissible
    obtain ⟨x,rfl⟩ := e.surjective u
    obtain ⟨y,rfl⟩ := e.surjective v
    have base := walks x y ((relabel_admissible S e x y).mp admissible)
    let iso := relabel_heavy G e (ρ*r)
    rw [size]
    convert base using 2
    rw [← SimpleGraph.card_set_walk_length_eq, ← SimpleGraph.card_set_walk_length_eq]
    have key := Nat.card_congr (Overfull.DoubleCover.walksIso _ iso x y L)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at key
    convert key.symm <;> rfl
  have row' (x : Fin (Fintype.card V)) : (Q x).card = H.degree x := by
    obtain ⟨x,rfl⟩ := e.surjective x
    simpa [Q,H,relabel_degree] using rows x
  have small' (x : Fin (Fintype.card V)) : (Fintype.card (Fin d)-(Q x).card:ℕ) ≤ ε*r*T.size := by
    simpa [size,Q] using small (e.symm x)
  have cols := relabel_columns e S P ε (by convert bal) (by convert miss)
  obtain ⟨f, proper, all⟩ := run (Fintype.card V) r E (Fin d) H Q T hr cap' (relabel_fits G S e fits)
    (size ▸ large) walks' row' small' cols.1 cols.2
  refine ⟨f, ?_, fun x i => ?_⟩
  · intro x a b ha hb eq
    exact proper ((relabel_incident G e x a).mpr ha) ((relabel_incident G e x b).mpr hb) eq
  · simpa only [Q, Function.comp_apply, Equiv.symm_apply_apply, H, relabel_incident] using all (e x) i

end Overfull.V64
