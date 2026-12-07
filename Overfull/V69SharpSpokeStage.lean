import Overfull.V69SharpTightShore
import Overfull.V64OutsideExpansionStage
import Overfull.V64SimplePaletteLeaf
import LeanPool.Vizing.Main

/-! Any collection containing the five outer vertices may be expanded
to cliques of order Δ in the spoke-weighted Petersen seed. The resulting
regular graph is simple, connected, feasible, and has index Δ+1. -/

namespace Overfull.V69.Sharp

open Finset Overfull.V64 Overfull.V64.Multigraph OutsideAttachments SharpPetersen
open scoped Classical

abbrev Seed (D : ℕ) := graph (spokeWeights D)

abbrev Stage (D : ℕ) (K : Finset PetersenVertex) := ExpansionStage (Seed D) D 1 (D+1) Kᶜ K

theorem spoke_stage {D : ℕ} (large : 5 ≤ D) (odd : Odd D) (K : Finset PetersenVertex)
    (outer : ∀ i, (false,i) ∈ K) : Nonempty (Stage D K) := by
  have obs := obstruction (spokeWeights D)
  rw [spokeDegree (by omega : 3 ≤ D)] at obs
  have safe (a) (ha : a ∈ Kᶜ) (b) (hb : b ∈ Kᶜ) : (Seed D).multiplicity a b ≤ 1 := by
    by_contra! h
    obtain ⟨i,pair⟩ := heavy_spoke D a b h
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (mem_compl.mp ha) (outer i)
    · exact (mem_compl.mp hb) (outer i)
  have grow (A : Finset PetersenVertex) : Nonempty (ExpansionStage (Seed D) D 1 (D+1) Kᶜ A) := by
    induction A using Finset.induction_on with
    | empty => exact expansion_start (by decide) obs safe
    | insert a A new ih =>
      obtain ⟨k,hk⟩ := odd
      exact ih.some.insert new (by decide) (by omega) (by omega : D+1=2*k+2) (by omega)
  exact grow K

variable {D : ℕ} {K : Finset PetersenVertex} (s : Stage D K)
local notation "H" => s.T.graph
local notation "π" => s.project

theorem stage_simple : (H).MultiplicityLE 1 := fun u v => s.cap u v (by simp) (by simp)

theorem stage_blocks (a : PetersenVertex) : (vertexFiber π a).card = 1 ∨
    (vertexFiber π a).card = D ∧ (H).Tight D (vertexFiber π a) := by
  by_cases ha : a ∈ K
  · simpa only [Nat.add_sub_cancel] using Or.inr (s.big a ha)
  · obtain ⟨v,hv⟩ := s.single a ha
    exact .inl (by simp [hv])

theorem stage_base_cut (T : Finset PetersenVertex) (non : T.Nonempty) (proper : T ≠ univ) :
    3 ≤ ((H).boundaryEdges (liftedShore π T)).card := by
  rw [boundary_project (H) (Seed D) π s.counted]
  have size := card_lt_card (ssubset_univ_iff.mpr proper)
  apply spoke_cut_at_least_three D T (card_pos.mpr non)
  exact size

theorem stage_tight_cases (large : 5 ≤ D) (X : Finset s.T.Vertex) (tight : (H).Tight D X) :
    X.card = 1 ∨ Xᶜ.card = 1 ∨ ∃ w, X = vertexFiber π w ∨ Xᶜ = vertexFiber π w := by
  let _ : DecidableEq PetersenVertex := fun _ _ => Classical.propDecidable _
  apply tight_shore_cases (H) π s.reg (stage_simple s) large (stage_blocks s) (stage_base_cut s) _ X tight
  intro T odd cut
  rw [boundary_project (H) (Seed D) π s.counted] at cut
  by_contra! no
  have all : Fintype.card PetersenVertex = 10 := by decide
  rw [card_compl,all] at no
  have bound := T.card_le_univ
  rw [all] at bound
  obtain ⟨k,eq⟩ := odd
  have bigger := spoke_odd_cut_large (D := D) (by omega) T (by omega)
  change D < ((Seed D).boundaryEdges T).card at bigger
  omega

theorem stage_connected : (H).Connected := by
  let _ : DecidableEq PetersenVertex := fun _ _ => Classical.propDecidable _
  have size := s.order_eq
  have non : Nonempty s.T.Vertex := Fintype.card_pos_iff.mp
    (show 0 < (H).order by omega)
  refine ⟨non,fun X hx proper => ?_⟩
  have crossed : 0 < ((H).boundaryEdges X).card := by
    by_cases has : ∃ w, Split (vertexFiber π w) X
    · obtain ⟨w,split⟩ := has
      rcases stage_blocks s w with single | ⟨sz,tight⟩
      · exact (not_split_single single split).elim
      have prod := cutProduct (H) sz tight (stage_simple s) (X := X)
      have pos := Nat.mul_pos (card_pos.mpr split.1) (card_pos.mpr split.2)
      rw [←prod] at pos
      apply pos.trans_le (card_le_card ?_)
      intro e he
      apply mem_filter.mpr
      refine ⟨mem_univ _,((H).crosses_iff_ends X e).mpr ?_⟩
      rcases (H).mem_edgesBetween.mp he with ⟨u,v⟩ | ⟨v,u⟩ <;> simp only [mem_inter,mem_sdiff] at u v <;> tauto
    · have eq := whole_blocks π X (fun w h => has ⟨w,h⟩)
      have ne : X.image π ≠ univ := by
        intro full
        apply proper
        rw [eq,full]
        ext v
        simp
      have bound := stage_base_cut s _ (hx.image π) ne
      rw [←eq] at bound
      omega
  obtain ⟨e,he⟩ := card_pos.mp crossed
  exact ⟨e,(mem_filter.mp he).2⟩

theorem simple_vizing {V E : Type} [Fintype V] [Fintype E] (G : Multigraph V E)
    {d : ℕ} (simple : G.MultiplicityLE 1) (bound : ∀ u, G.degree u ≤ d) : G.Colorable (d+1) := by
  let J := G.bundleSupport
  have maxD := J.maxDegree_le_of_forall_degree_le d (fun v =>
    (Marking.simple_degree_eq G simple v).symm.trans_le (bound v))
  obtain ⟨c⟩ := (LeanPool.Vizing.lineGraph_colorable J).mono (show J.maxDegree+1 ≤ d+1 by omega)
  let edge (e : E) : J.edgeSet := ⟨G.unorderedEnds e,(G.edge_mem_bundleSupport _).mpr ⟨e,G.mem_bundle_iff.mpr rfl⟩⟩
  have inj : Function.Injective edge := by
    intro e f eq
    have same := congrArg Subtype.val eq
    exact (card_le_one.mp (Marking.simple_bundle_size G simple (G.unorderedEnds e))) e
      (G.mem_bundle_iff.mpr rfl) f (G.mem_bundle_iff.mpr same.symm)
  refine ⟨fun e => c (edge e),?_⟩
  intro v e f he hf same
  by_contra different
  exact c.valid (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨fun eq => different (inj eq),v,
    G.incident_iff_mem_unorderedEnds.mp he,G.incident_iff_mem_unorderedEnds.mp hf⟩) same

theorem stage_index : (H).chromaticIndex = D+1 := by
  have upper := (H).chromaticIndex_le_of_colorable (simple_vizing (H) (stage_simple s) (fun u => (s.reg u).le))
  have lower : ¬(H).chromaticIndex ≤ D := fun h => s.lower ((H).colorable_of_chromaticIndex_le h)
  omega

end Overfull.V69.Sharp
