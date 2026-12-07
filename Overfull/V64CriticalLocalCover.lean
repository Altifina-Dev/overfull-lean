import Overfull.V64CriticalVisitedBlock

/-! Pair the unassigned internal colors with the omitted cycles. A visited
cycle uses its two crossing classes; an omitted cycle uses the internal
factor containing its assigned color. -/

namespace Overfull.V64.Multigraph.BoundaryPairing

open Finset
open scoped Classical

variable {V E I : Type*} [Fintype E] [Fintype I] {G : Multigraph V E} {B : Finset V} {d : ℕ}

noncomputable def unused (P : G.BoundaryPairing B d) : Finset (Fin d) := (univ.image P.boundary)ᶜ

theorem unused_card (P : G.BoundaryPairing B d) : P.unused.card = d-(G.boundaryEdges B).card := by
  simp [unused,card_compl,card_image_of_injective _ P.boundary.injective]

theorem local_cover (P : G.BoundaryPairing B d) (tight : G.Tight d B) (C : I → Finset (G.boundaryEdges B))
    (crossing : ∀ b, ∃ t, b ∈ C t) (shape : ∀ t, (C t).card = 2 ∨ (C t).card = 0)
    (blanks : (univ.filter fun t => (C t).card = 0).card = P.unused.card)
    (supply : ∀ j ∈ P.unused, ∃ F, P.insideClass j ⊆ F ∧ (G.inducedOn B).SpanningTwoFactor F) :
    ∃ A : I → Finset (G.inducedEdges B), (∀ e, ∃ t, e ∈ A t) ∧
      ∀ t (v : B), ((C t).filter fun b => G.Incident v.val b.val).card + ((G.inducedOn B).onEdges (A t)).degree v = 2 := by
  let O := univ.filter fun t => (C t).card = 0
  let σ : O ≃ P.unused := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using blanks)
  choose F includeClass regular using supply
  let A (t : I) := if h : t ∈ O then F (σ ⟨t,h⟩).val (σ ⟨t,h⟩).property else P.visitedClasses (C t)
  refine ⟨A,?_,?_⟩
  · intro e
    let j := P.inside e
    have mem : e ∈ P.insideClass j := mem_filter.mpr ⟨mem_univ _,rfl⟩
    by_cases paired : ∃ b, P.boundary b = j
    · obtain ⟨b,hb⟩ := paired
      obtain ⟨t,inC⟩ := crossing b
      have positive := card_pos.mpr ⟨b,inC⟩
      have live : t ∉ O := fun h => positive.ne' (mem_filter.mp h).2
      refine ⟨t,?_⟩
      rw [show A t = P.visitedClasses (C t) by simp [A,live]]
      exact mem_biUnion.mpr ⟨b,inC,hb ▸ mem⟩
    · have free : j ∈ P.unused := mem_compl.mpr (fun h => by
        obtain ⟨b,_,eq⟩ := mem_image.mp h
        exact paired ⟨b,eq⟩)
      let t := σ.symm ⟨j,free⟩
      have eq : (σ t).val = j := congrArg Subtype.val (σ.apply_symm_apply _)
      refine ⟨t.val,?_⟩
      simp only [A,dite_eq_left t.property]
      exact includeClass _ _ (eq ▸ mem)
  · intro t v
    by_cases h : t ∈ O
    · have empty := card_eq_zero.mp (mem_filter.mp h).2
      rw [show A t = F (σ ⟨t,h⟩).val (σ ⟨t,h⟩).property from dite_eq_left h]
      simpa only [empty,filter_empty,card_empty,zero_add] using regular (σ ⟨t,h⟩).val (σ ⟨t,h⟩).property v
    · have nonzero : (C t).card ≠ 0 := fun eq => h (mem_filter.mpr ⟨mem_univ _,eq⟩)
      rw [show A t = P.visitedClasses (C t) from dite_eq_right h]
      exact P.visitedClasses_degree tight (C t) ((shape t).resolve_right nonzero) v

end Overfull.V64.Multigraph.BoundaryPairing
