import Overfull.V64SharpAttachments
import Overfull.V64SharpRegularFamily

/-! Expand precisely the four attachments x₀, x₁, w₂ and x₃. All bundles
in the resulting graph have capacity r except possibly w₄x₄ and w₄w₁. -/

namespace Overfull.V64.SharpExpansion

open Finset PetersenWeights
open scoped Classical

def ProtectedPair {V : Type*} (p : Fin 3 → V) (a b : V) :=
  (a = p 0 ∧ (b = p 1 ∨ b = p 2)) ∨ (b = p 0 ∧ (a = p 1 ∨ a = p 2))

structure AttachmentStage (n h D r t : ℕ) where
  T : FiniteGraph
  mark : Fin 3 ↪ T.Vertex
  X : Finset T.Vertex
  size : X.card = h
  avoid : ∀ j, mark j ∉ X
  order_eq : T.graph.order = n
  reg : T.graph.Regular D
  cover : T.graph.PerfectMatchingCover 2 (2*D)
  upper : T.graph.Colorable (D+1)
  lower : ¬ T.graph.Colorable D
  spoke : T.graph.multiplicity (mark 0) (mark 1) = SharpPetersen.copies (SharpPetersen.attachments D r t) 14
  pentagon : T.graph.multiplicity (mark 0) (mark 2) = SharpPetersen.copies (SharpPetersen.attachments D r t) 9
  heavy : ∀ a b, r < T.graph.multiplicity a b → ProtectedPair mark a b ∨ a ∈ X ∨ b ∈ X

private def pins : Fin 3 ↪ PetersenVertex := ⟨![(true,4),(false,4),(true,1)], by decide⟩

private def positions : Finset PetersenVertex := {(false,0),(false,1),(true,2),(false,3)}

private theorem positions_card : positions.card = 4 := by decide

private theorem pins_avoid : ∀ j, pins j ∉ positions := by decide

private theorem classified_slots : ∀ s : Slot,
    ProtectedPair pins (ends s).1 (ends s).2 ∨ (ends s).1 ∈ positions ∨
      (ends s).2 ∈ positions ∨ s=6 ∨ s=8 := by
  unfold ProtectedPair
  decide

private theorem flipPair {V : Type*} {p : Fin 3 → V} {u v : V} :
    ProtectedPair p u v ↔ ProtectedPair p v u := or_comm

theorem attachment_start {D r t : ℕ} (hr : 0 < r) (ht : 0 < t) (large : 4*r ≤ D) :
    Nonempty (AttachmentStage 10 4 D r t) := by
  classical
  let c := SharpPetersen.attachments D r t
  let G := SharpPetersen.graph c
  let T : FiniteGraph := {Vertex := PetersenVertex, Edge := SharpPetersen.Edge c, graph := G}
  have data := SharpPetersen.attachment_bundles hr ht large
  have d : SharpPetersen.degree c = D := data.1
  have chi : G.chromaticIndex = D+1 := (SharpPetersen.chromaticIndex c).trans (congrArg (· + 1) d)
  have bundle (s : Slot) : G.multiplicity (ends s).1 (ends s).2 = SharpPetersen.copies c s :=
    ((SharpPetersen.layout c).weight_eq_multiplicity s).symm.trans (SharpPetersen.weight c s)
  refine ⟨⟨T, pins, positions, positions_card, pins_avoid, ?_, ?_, ?_,
    G.colorable_of_chromaticIndex_le chi.le, ?_, ?_, bundle 9, ?_⟩⟩
  · change Fintype.card PetersenVertex = 10
    decide
  · simpa only [d] using SharpPetersen.regular c
  · simpa only [d] using SharpPetersen.doubleCover c
  · intro h
    have := G.chromaticIndex_le_of_colorable h
    omega
  · exact (swap_multiplicity G _ _).trans (bundle 14)
  · intro a b high
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < G.multiplicity a b from Nat.zero_lt_of_lt high)
    have pair : ends e.1 = (a,b) ∨ ends e.1 = (b,a) := (mem_filter.mp he).2
    have big : r < SharpPetersen.copies c e.1 := by
      rw [← bundle]
      rcases pair with eq | eq
      · simpa only [eq] using high
      · simpa only [eq,swap_multiplicity G b a] using high
    have six : e.1 ≠ 6 := fun h => big.ne (h ▸ data.2.2.1.symm)
    have eight : e.1 ≠ 8 := fun h => big.ne (h ▸ data.2.2.2.1.symm)
    have good : ProtectedPair pins (ends e.1).1 (ends e.1).2 ∨ (ends e.1).1 ∈ positions ∨
        (ends e.1).2 ∈ positions := by
      rcases classified_slots e.1 with h | h | h | h | h <;> tauto
    rcases pair with eq | eq
    · simpa only [eq] using good
    · rw [eq] at good
      exact good.elim (fun h => Or.inl (flipPair.mp h)) (fun h => Or.inr h.symm)

theorem attachment_replace {n h D r t k : ℕ} (s : AttachmentStage n (h+1) D r t)
    (hD : 3 ≤ D) (hr : 0 < r) (cap : D ≤ r*(2*k+1)) :
    Nonempty (AttachmentStage (n+2*k) h D r t) := by
  classical
  let T := s.T
  let R := s.T.graph
  obtain ⟨x,hx⟩ := card_pos.mp (by have := s.size; omega : 0 < s.X.card)
  obtain ⟨P,_,regL,factor,bound,_,_⟩ := SharpRounds.gadget hr hD cap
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
  have sizeY : Y.card = h := by
    simp only [Y,card_image_of_injective _ inj,card_univ,Fintype.card_coe]
    exact Nat.succ.inj ((card_erase_add_one hx).trans s.size)
  have avoidY (j : Fin 3) : Sum.inl (keep j) ∉ Y := by
    intro hit
    obtain ⟨v,_,eq⟩ := mem_image.mp hit
    have same : v.val = s.mark j := congrArg (Multigraph.replacementProjection x none) eq
    exact s.avoid j (same ▸ (mem_erase.mp v.property).2)
  refine ⟨⟨U, mark, Y, sizeY, avoidY, ?_, R.regular_replaceVertex L x none pairing s.reg regL,
    R.perfectMatchingCover_replaceVertex L x none pairing s.cover factor,
    R.colorable_replaceVertex L x none pairing s.upper factor,
    fun h => s.lower (R.colorable_of_replaceVertex L x none pairing (by omega) factor h),
    (R.multiplicity_replaceVertex_left L x none pairing (keep 0) (keep 1)).trans s.spoke,
    (R.multiplicity_replaceVertex_left L x none pairing (keep 0) (keep 2)).trans s.pentagon, ?_⟩⟩
  · have sizeL : L.order = 2*k+2 := SharpRounds.order P
    have sizeR : R.order = n := s.order_eq
    have order := R.order_replaceVertex L x none pairing
    rw [sizeL,sizeR] at order
    exact order.trans (by omega)
  · rintro (a | a) (b | b) high
    · have h := s.heavy a.val b.val (by rwa [← R.multiplicity_replaceVertex_left L x none pairing a b])
      rcases h with p | ha | hb
      · apply Or.inl
        unfold ProtectedPair at p ⊢
        have lift {u : {a : T.Vertex // a ≠ x}} {j : Fin 3} (h : u.val = s.mark j) :
            Sum.inl u = mark j := congrArg Sum.inl (Subtype.ext h)
        rcases p with ⟨h,h' | h'⟩ | ⟨h,h' | h'⟩
        · exact Or.inl ⟨lift h,Or.inl (lift h')⟩
        · exact Or.inl ⟨lift h,Or.inr (lift h')⟩
        · exact Or.inr ⟨lift h,Or.inl (lift h')⟩
        · exact Or.inr ⟨lift h,Or.inr (lift h')⟩
      · exact Or.inr (Or.inl (contains a ha))
      · exact Or.inr (Or.inr (contains b hb))
    · exact (high.not_ge ((R.multiplicity_replaceVertex_cross L x none pairing a b).trans (bound _ _))).elim
    · have sym := swap_multiplicity S (.inr a) (.inl b)
      exact (high.not_ge (sym.le.trans ((R.multiplicity_replaceVertex_cross L x none pairing b a).trans (bound _ _)))).elim
    · exact (high.not_ge ((R.multiplicity_replaceVertex_right L x none pairing a b).le.trans (bound _ _))).elim

theorem attachment_expansion {D r t : ℕ} (hr : 0 < r) (ht : 0 < t) (large : 4*r ≤ D) :
    Nonempty (AttachmentStage (4*evenOrder D r hr+2) 0 D r t) := by
  let q := evenOrder D r hr
  let k := (q-2)/2
  have qmin : 2 ≤ q := evenOrder_two_le D hr
  obtain ⟨u,hu⟩ := evenOrder_even D hr
  change q = u+u at hu
  have qk : q = 2*k+2 := by dsimp [k]; omega
  have cap : D ≤ r*(2*k+1) := by
    have h := evenOrder_capacity D hr
    change D ≤ r*(q-1) at h
    simpa only [show q-1 = 2*k+1 by omega] using h
  have hD : 3 ≤ D := by omega
  obtain ⟨s₀⟩ := attachment_start hr ht large
  obtain ⟨s₁⟩ := attachment_replace (h := 3) s₀ hD hr cap
  obtain ⟨s₂⟩ := attachment_replace (h := 2) s₁ hD hr cap
  obtain ⟨s₃⟩ := attachment_replace (h := 1) s₂ hD hr cap
  obtain ⟨s₄⟩ := attachment_replace (h := 0) s₃ hD hr cap
  exact ⟨(show 10+2*k+2*k+2*k+2*k = 4*q+2 by omega) ▸ s₄⟩

end Overfull.V64.SharpExpansion
