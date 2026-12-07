import Overfull.V64GeneralClassPackingGeometry

/-! Regular obstructions require two deletions. A local three-coloring
agrees at all surviving residual edges except one on each pentagon. -/

namespace Overfull.V64

open Finset PetersenWeights
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {G : Multigraph V E} {D : ℕ}

namespace PetersenPacking

private def threeColor (v : PetersenVertex) : Slot → Fin 3 :=
  ![0,1,0,1,(if v.2 = 4 then 0 else 1),0,1,1,(if v.2 = 3 then 0 else 1),0,2,2,2,2,2]

private theorem threeColor_proper : ∀ v s t, s ∈ vertexSlots v → t ∈ vertexSlots v →
    threeColor v s = threeColor v t → s = t := by decide +kernel

private theorem threeColor_agrees : ∀ s : Slot, s ≠ 4 → s ≠ 8 → ∀ u v, threeColor u s = threeColor v s := by decide +kernel

theorem colorable_erase_two (p : PetersenPacking G D) :
    ∃ B : Finset E, B.card = 2 ∧ (G.onEdges Bᶜ).Colorable D := by
  classical
  let B : Finset E := {(p.edge 4).val,(p.edge 8).val}
  have size : B.card = 2 := card_pair (fun same => (by decide : (4 : Slot) ≠ 8) (p.edge_injective same))
  let P := p.lifted
  let residualColor (e : E) := threeColor (p.project (G.ends e).1) (P.slot e)
  have read (e : ↥(Bᶜ : Finset E)) (base : P.label e.val = none) (v : V) (inc : G.Incident v e.val) :
      residualColor e.val = threeColor (p.project v) (P.slot e.val) := by
    rcases inc with rfl | rfl
    · rfl
    · by_cases eq : p.project (G.ends e.val).1 = p.project (G.ends e.val).2
      · simp only [residualColor,eq]
      · have retained := mem_compl.mp e.property
        have place := p.lifted_surviving eq base
        have outside : P.slot e.val ≠ 4 ∧ P.slot e.val ≠ 8 := by
          refine ⟨?_,?_⟩
          · intro h
            rw [h] at place
            exact retained (place ▸ mem_insert_self ..)
          · intro h
            rw [h] at place
            exact retained (place ▸ mem_insert_of_mem (mem_singleton_self _))
        exact threeColor_agrees _ outside.1 outside.2 _ _
  have tagged (e : E) (no : e ∉ P.residual) : ∃ i : P.ExtraIndex, e ∈ P.indexedExtra i := by
    cases h : P.label e with
    | none => exact (no (P.mem_residual.mpr h)).elim
    | some x =>
      obtain ⟨j,k⟩ := x
      exact ⟨⟨j,⟨k,P.range e j k h⟩⟩,P.mem_extraSet.mpr h⟩
  let color (e : ↥(Bᶜ : Finset E)) : Fin 3 ⊕ P.ExtraIndex :=
    if h : e.val ∈ P.residual then Sum.inl (residualColor e.val) else Sum.inr (tagged e.val h).choose
  let number : (Fin 3 ⊕ P.ExtraIndex) ≃ Fin D := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,P.card_extraIndex]
    have := P.degree_eq
    omega)
  refine ⟨B,size,number ∘ color,?_⟩
  intro v e f he hf equal
  have same := number.injective equal
  by_cases a : e.val ∈ P.residual <;> by_cases b : f.val ∈ P.residual
  · have eq : residualColor e.val = residualColor f.val := by simpa [color,a,b] using same
    have le := P.mem_residual.mp a
    have lf := P.mem_residual.mp b
    rw [read e le v he,read f lf v hf] at eq
    have slot := threeColor_proper _ _ _ (p.slot_at_vertex he) (p.slot_at_vertex hf) eq
    have sameParent := (p.eq_edge (s := P.slot e.val) rfl le).trans (p.eq_edge slot.symm lf).symm
    exact Subtype.ext (p.parent_injective_at he hf sameParent)
  · simp [color,a,b] at same
  · simp [color,a,b] at same
  · have idx : (tagged e.val a).choose = (tagged f.val b).choose := by simpa [color,a,b] using same
    let i := (tagged f.val b).choose
    have use : e.val ∈ P.indexedExtra i := (congrArg (fun u => e.val ∈ P.indexedExtra u) idx).mp (tagged e.val a).choose_spec
    exact Subtype.ext ((P.extra_perfect i.2.isLt).1 use (tagged f.val b).choose_spec he hf)

end PetersenPacking

namespace Multigraph

/-- The minimum number of edge copies deleted to obtain a coloring with d colors. -/
def HasResistance (d k : ℕ) : Prop :=
  (∃ B : Finset E, B.card = k ∧ (G.onEdges Bᶜ).Colorable d) ∧
  ∀ B : Finset E, (G.onEdges Bᶜ).Colorable d → k ≤ B.card

theorem regular_resistance_ge_two (reg : G.Regular D) (even : Even G.order) (bad : ¬ G.Colorable D)
    (B : Finset E) (col : (G.onEdges Bᶜ).Colorable D) : 2 ≤ B.card := by
  classical
  by_contra! h
  have ex (e : E) (one : B ⊆ {e}) : False := by
    let z := (G.ends e).1
    let U := (univ : Finset V).erase z
    have sub : G.inducedEdges U ⊆ Bᶜ := by
      intro f hf
      apply mem_compl.mpr
      intro hb
      have eq := mem_singleton.mp (one hb)
      subst f
      exact (notMem_erase z univ) (G.mem_inducedEdges.mp hf).1
    obtain ⟨c,proper⟩ := G.colorable_onEdges_mono sub col
    apply bad (G.colorable_of_vertexDeletion z reg even ?_)
    exact ⟨c,fun {v f g} hf hg same => @proper v.val f g ((G.incident_inducedOn_iff v f).mp hf)
      ((G.incident_inducedOn_iff v g).mp hg) same⟩
  rcases Nat.eq_zero_or_pos B.card with zero | pos
  · have eq := card_eq_zero.mp zero
    obtain ⟨c,proper⟩ := col
    let j (e : E) : ↥(Bᶜ : Finset E) := ⟨e,by simp [eq]⟩
    exact bad ⟨fun e => c (j e),fun {v e f} he hf same =>
      congrArg Subtype.val (@proper v (j e) (j f) he hf same)⟩
  · obtain ⟨e,eq⟩ := card_eq_one.mp (show B.card = 1 by omega)
    exact ex e eq.le

end Multigraph
end Overfull.V64
