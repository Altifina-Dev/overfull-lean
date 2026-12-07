import Overfull.V64SharpRegularFamily
import Overfull.V64SharpDeletedReplacement

/-! Four replacements while retaining the outer vertex to be deleted,
its spoke mate, and an inner vertex having no edge to it. -/

namespace Overfull.V64.SharpExpansion

open Finset
open scoped Classical

structure PuncturedStage (n t D r : ℕ) where
  T : FiniteGraph
  mark : Fin 3 ↪ T.Vertex
  X : Finset T.Vertex
  count : X.card = t
  avoid : ∀ j, mark j ∉ X
  order_eq : T.graph.order = n
  reg : T.graph.Regular D
  connected : (T.graph.vertexDeletion (mark 0)).Connected
  cover : T.graph.PerfectMatchingCover 2 (2*D)
  upper : T.graph.Colorable (D+1)
  lower : ¬ T.graph.Colorable D
  spoke : T.graph.multiplicity (mark 0) (mark 1) = D-2
  nonedge : T.graph.multiplicity (mark 0) (mark 2) = 0
  heavy : ∀ a b, r < T.graph.multiplicity a b → a = mark 0 ∨ b = mark 0 ∨ a ∈ X ∨ b ∈ X
  full : r < D → t < 4 → ∃ a b : T.Vertex, a ≠ b ∧ a ≠ mark 0 ∧ b ≠ mark 0 ∧ T.graph.multiplicity a b = r

private def pins : Fin 3 ↪ PetersenVertex := ⟨![(false,0),(true,0),(true,1)], by decide⟩

private def four : Finset PetersenVertex := {(false,1),(false,2),(false,3),(false,4)}

private theorem four_card : four.card = 4 := by decide

private theorem pins_outside : ∀ j, pins j ∉ four := by decide

theorem punctured_start {D r : ℕ} (hD : 3 ≤ D) (hr : 0 < r) :
    Nonempty (PuncturedStage 10 4 D r) := by
  classical
  let c := SharpPetersen.spokeWeights D
  let G := SharpPetersen.graph c
  let T : FiniteGraph := {Vertex := PetersenVertex, Edge := SharpPetersen.Edge c, graph := G}
  have d : SharpPetersen.degree c = D := SharpPetersen.spokeDegree hD
  have chi : G.chromaticIndex = D+1 := (SharpPetersen.chromaticIndex c).trans (congrArg (· + 1) d)
  refine ⟨⟨T, pins, four, four_card, pins_outside, ?_, ?_, SharpPetersen.deletionConnected c _, ?_,
    G.colorable_of_chromaticIndex_le chi.le, ?_, ?_, ?_, ?_, by omega⟩⟩
  · change Fintype.card PetersenVertex = 10
    decide
  · simpa only [d] using SharpPetersen.regular c
  · simpa only [d] using SharpPetersen.doubleCover c
  · intro h
    have := G.chromaticIndex_le_of_colorable h
    omega
  · have eq := ((SharpPetersen.layout c).weight_eq_multiplicity 10).symm.trans (SharpPetersen.weight c 10)
    change G.multiplicity (false,0) (true,0) = D-2
    change G.multiplicity (false,0) (true,0) = 1+0+(D-3) at eq
    omega
  · change G.multiplicity (false,0) (true,1) = 0
    apply Nat.eq_zero_of_not_pos
    intro pos
    have := (SharpPetersen.support c (false,0) (true,1)).mp pos
    exact (by decide : ¬ PetersenAdjacent (false,0) (true,1)) this
  · intro a b high
    obtain ⟨i,pair⟩ := SharpPetersen.heavy_spoke D a b (lt_of_le_of_lt hr high)
    have cases : ∀ i : Fin 5, (false,i) = pins 0 ∨ (false,i) ∈ four := by decide
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases cases i with h | h <;> tauto

theorem punctured_replace {n t D r k : ℕ} (s : PuncturedStage n (t+1) D r)
    (hD : 3 ≤ D) (hr : 0 < r) (cap : D ≤ r*(2*k+1)) :
    Nonempty (PuncturedStage (n+2*k) t D r) := by
  classical
  let T := s.T
  let R := s.T.graph
  obtain ⟨x,hx⟩ := card_pos.mp (by have := s.count; omega : 0 < s.X.card)
  obtain ⟨P,_,regL,factor,bound,connected,full⟩ := SharpRounds.gadget hr hD cap
  let L := SharpRounds.graph P
  let pairing : R.incidentEdges x ≃ L.incidentEdges none :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe]; exact (s.reg x).trans (regL none).symm)
  let U := T.replaced L x none pairing
  let S := R.replaceVertex L x none pairing
  let keep (j : Fin 3) : {v : T.Vertex // v ≠ x} := ⟨s.mark j,fun h => s.avoid j (h ▸ hx)⟩
  let mark : Fin 3 ↪ U.Vertex :=
    ⟨fun j => .inl (keep j),fun a b eq => s.mark.injective (congrArg (Multigraph.replacementProjection x none) eq)⟩
  let toLeft (v : ↥(s.X.erase x)) : Multigraph.ReplacementVertex x (none : ReplacementGadget.Vertex k) :=
    .inl ⟨v.val,(mem_erase.mp v.property).1⟩
  let Y := univ.image toLeft
  have inj : Function.Injective toLeft := fun _ _ h => Subtype.ext (congrArg (Multigraph.replacementProjection x none) h)
  have contains (v : {a : T.Vertex // a ≠ x}) (hv : v.val ∈ s.X) : Sum.inl v ∈ Y := by
    let b : ↥(s.X.erase x) := ⟨v.val,mem_erase.mpr ⟨v.property,hv⟩⟩
    exact mem_image.mpr ⟨b,mem_univ _,rfl⟩
  have sizeY : Y.card = t := by
    simp only [Y,card_image_of_injective _ inj,card_univ,Fintype.card_coe]
    exact Nat.succ.inj ((card_erase_add_one hx).trans s.count)
  have avoidY (j : Fin 3) : Sum.inl (keep j) ∉ Y := by
    intro h
    obtain ⟨v,_,eq⟩ := mem_image.mp h
    have same : v.val = s.mark j := congrArg (Multigraph.replacementProjection x none) eq
    exact s.avoid j (same ▸ (mem_erase.mp v.property).2)
  refine ⟨⟨U, mark, Y, sizeY, avoidY, ?_, R.regular_replaceVertex L x none pairing s.reg regL,
    R.connected_delete_old_replaceVertex L x none pairing (keep 0) s.connected connected,
    R.perfectMatchingCover_replaceVertex L x none pairing s.cover factor,
    R.colorable_replaceVertex L x none pairing s.upper factor,
    fun h => s.lower (R.colorable_of_replaceVertex L x none pairing (by omega) factor h),
    (R.multiplicity_replaceVertex_left L x none pairing (keep 0) (keep 1)).trans s.spoke,
    (R.multiplicity_replaceVertex_left L x none pairing (keep 0) (keep 2)).trans s.nonedge, ?_, ?_⟩⟩
  · have order := R.order_replaceVertex L x none pairing
    have sizeL : L.order = 2*k+2 := SharpRounds.order P
    have sizeR : R.order = n := s.order_eq
    rw [sizeL,sizeR] at order
    exact order.trans (by omega)
  · rintro (a | a) (b | b) high
    · have h := s.heavy a.val b.val (by rwa [← R.multiplicity_replaceVertex_left L x none pairing a b])
      rcases h with h | h | h | h
      · exact Or.inl (congrArg Sum.inl (Subtype.ext h))
      · exact Or.inr (Or.inl (congrArg Sum.inl (Subtype.ext h)))
      · exact Or.inr (Or.inr (Or.inl (contains a h)))
      · exact Or.inr (Or.inr (Or.inr (contains b h)))
    · exact (high.not_ge ((R.multiplicity_replaceVertex_cross L x none pairing a b).trans (bound _ _))).elim
    · have sym := swap_multiplicity S (.inr a) (.inl b)
      exact (high.not_ge (sym.le.trans ((R.multiplicity_replaceVertex_cross L x none pairing b a).trans (bound _ _)))).elim
    · exact (high.not_ge ((R.multiplicity_replaceVertex_right L x none pairing a b).le.trans (bound _ _))).elim
  · intro strict _
    have kp : 0 < k := by
      by_contra! zero
      have eq : k = 0 := by omega
      simp [eq] at cap
      omega
    obtain ⟨a,b,distinct,equal⟩ := full strict kp
    let a' : {u : ReplacementGadget.Vertex k // u ≠ none} := ⟨some a,by simp⟩
    let b' : {u : ReplacementGadget.Vertex k // u ≠ none} := ⟨some b,by simp⟩
    exact ⟨.inr a', .inr b', fun eq => distinct (Option.some.inj (congrArg Subtype.val (Sum.inr.inj eq))),
      Sum.inr_ne_inl,Sum.inr_ne_inl,(R.multiplicity_replaceVertex_right L x none pairing a' b').trans equal⟩

end Overfull.V64.SharpExpansion
