import Overfull.V69SharpSplitBlock
import Overfull.V69SharpProjection

/-! Classification of a tight odd shore in a graph obtained by expanding
specified vertices of the weighted Petersen graph to odd cliques. -/

namespace Overfull.V69.Sharp

open Finset Overfull.V64 Overfull.V64.Multigraph
open scoped Classical

variable {V E W : Type*} [Fintype V] [Fintype E] [Fintype W]

omit [Fintype W] in
theorem whole_blocks (π : V → W) (X : Finset V) (whole : ∀ w, ¬Split (vertexFiber π w) X) :
    X = liftedShore π (X.image π) := by
  ext v
  rw [mem_liftedShore]
  refine ⟨mem_image_of_mem π,?_⟩
  rintro h
  obtain ⟨u,hu,eq⟩ := mem_image.mp h
  by_contra hv
  exact whole (π v) ⟨⟨u,mem_inter.mpr ⟨mem_vertexFiber.mpr eq,hu⟩⟩,
    ⟨v,mem_sdiff.mpr ⟨mem_vertexFiber.mpr rfl,hv⟩⟩⟩

omit [Fintype V] in
theorem not_split_single {B X : Finset V} (singleton : B.card = 1) : ¬Split B X := by
  intro h
  have := card_sdiff_add_card_inter B X
  have := card_pos.mpr h.1
  have := card_pos.mpr h.2
  omega

variable (G : Multigraph V E) (π : V → W) {D : ℕ}

private theorem one_sided {X : Finset V} {w : W} {v : V}
    (reg : G.Regular D) (simple : G.MultiplicityLE 1) (large : 5 ≤ D)
    (blocks : ∀ w, (vertexFiber π w).card = 1 ∨
      (vertexFiber π w).card = D ∧ G.Tight D (vertexFiber π w))
    (baseCut : ∀ T : Finset W, T.Nonempty → T ≠ univ → 3 ≤ (G.boundaryEdges (liftedShore π T)).card)
    (cut : (G.boundaryEdges X).card = D) (split : Split (vertexFiber π w) X)
    (one : vertexFiber π w ∩ X = {v}) : X = {v} := by
  obtain h | ⟨sz,tight⟩ := blocks w
  · exact (not_split_single h split).elim
  have hv := mem_inter.mp (one ▸ mem_singleton_self v : v ∈ vertexFiber π w ∩ X)
  let Y := X.erase v
  have little : (G.boundaryEdges Y).card ≤ 2 := cut_after_removal G reg simple sz tight one cut
  have whole (b : W) : ¬Split (vertexFiber π b) Y := by
    rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    obtain ⟨ib, iy⟩ := mem_inter.mp hi
    obtain ⟨jb, jy⟩ := mem_sdiff.mp hj
    have ix := (mem_erase.mp iy).2
    have iv := (mem_erase.mp iy).1
    by_cases same : b = w
    · subst b
      exact iv (mem_singleton.mp (one ▸ mem_inter.mpr ⟨ib,ix⟩))
    · have diff : j ≠ v := fun eq => same
          ((mem_vertexFiber.mp jb).symm.trans ((congrArg π eq).trans (mem_vertexFiber.mp hv.1)))
      have original : Split (vertexFiber π b) X := ⟨⟨i,mem_inter.mpr ⟨ib,ix⟩⟩,
        ⟨j,mem_sdiff.mpr ⟨jb,fun jx => jy (mem_erase.mpr ⟨diff,jx⟩)⟩⟩⟩
      rcases blocks b with sing | ⟨sb,tb⟩
      · exact not_split_single sing original
      · apply unique_split G large sz sb tight tb simple cut _ split original
        exact disjoint_left.mpr (fun k ha hb => same
          ((mem_vertexFiber.mp hb).symm.trans (mem_vertexFiber.mp ha)))
  have eqY := whole_blocks π Y whole
  have miss : v ∉ Y := notMem_erase v X
  have proper : Y.image π ≠ univ := by
    intro eq
    have : v ∈ liftedShore π (Y.image π) := (mem_liftedShore ..).mpr (eq ▸ mem_univ _)
    exact miss (eqY ▸ this)
  have empty : Y = ∅ := by
    by_contra ne
    have pos := (nonempty_iff_ne_empty.mpr ne).image π
    have three := baseCut _ pos proper
    rw [←eqY] at three
    omega
  have ins := insert_erase hv.2
  change insert v Y = X at ins
  simpa [empty] using ins.symm

/-- The nontrivial whole shores are precisely the clique blocks and their
complements, provided the base has no other tight odd shore. -/
theorem tight_shore_cases (reg : G.Regular D) (simple : G.MultiplicityLE 1) (large : 5 ≤ D)
    (blocks : ∀ w, (vertexFiber π w).card = 1 ∨
      (vertexFiber π w).card = D ∧ G.Tight D (vertexFiber π w))
    (baseCut : ∀ T : Finset W, T.Nonempty → T ≠ univ → 3 ≤ (G.boundaryEdges (liftedShore π T)).card)
    (baseOdd : ∀ T : Finset W, Odd T.card → (G.boundaryEdges (liftedShore π T)).card = D →
      T.card = 1 ∨ Tᶜ.card = 1) (X : Finset V) (tight : G.Tight D X) :
    X.card = 1 ∨ Xᶜ.card = 1 ∨ ∃ w, X = vertexFiber π w ∨ Xᶜ = vertexFiber π w := by
  have cut := G.boundary_of_tight_regular reg tight
  by_cases some : ∃ w, Split (vertexFiber π w) X
  · obtain ⟨w,split⟩ := some
    obtain h | ⟨sz,t⟩ := blocks w
    · exact (not_split_single h split).elim
    rcases single_side G large sz t simple cut split with inside | outside
    · obtain ⟨v,hv⟩ := card_eq_one.mp inside
      rw [one_sided G π reg simple large blocks baseCut cut split hv]
      exact .inl (card_singleton _)
    · have equal : vertexFiber π w ∩ Xᶜ = vertexFiber π w \ X := by ext; simp
      have diff : vertexFiber π w \ Xᶜ = vertexFiber π w ∩ X := by ext; simp
      obtain ⟨v,hv⟩ := card_eq_one.mp (by rwa [equal] : (vertexFiber π w ∩ Xᶜ).card=1)
      have swapped : Split (vertexFiber π w) Xᶜ := ⟨equal ▸ split.2,diff ▸ split.1⟩
      have cc : (G.boundaryEdges Xᶜ).card = D := by rw [G.boundaryEdges_compl,cut]
      exact .inr (.inl (by rw [one_sided G π reg simple large blocks baseCut cc swapped hv,card_singleton]))
  · let T := X.image π
    have eq := whole_blocks π X (fun w h => some ⟨w,h⟩)
    have odd (w) : Odd (vertexFiber π w).card := (blocks w).elim (fun h => h ▸ odd_one) (fun h => h.2.1)
    have proj := baseOdd T (odd_project π odd T (eq ▸ tight.1)) (eq ▸ cut)
    refine .inr (.inr ?_)
    rcases proj with left | right
    · obtain ⟨w,hw⟩ := card_eq_one.mp left
      exact ⟨w,.inl (eq.trans (by change liftedShore π T = _; ext v; simp [hw]))⟩
    · obtain ⟨w,hw⟩ := card_eq_one.mp right
      refine ⟨w,.inr ?_⟩
      rw [eq]
      ext v
      change v ∈ (liftedShore π T)ᶜ ↔ _
      rw [mem_compl,mem_liftedShore,←mem_compl,hw,mem_singleton,mem_vertexFiber]

end Overfull.V69.Sharp
