import Overfull.ReplacementGadget
import Overfull.V64VertexDeletion

/-! The selected factors of the uniform complete multigraph used for the
vertex replacements in Section 10. A round index can occur up to r times. -/

namespace Overfull.V64.SharpRounds

open Finset SimpleGraph ReplacementGadget

abbrev Round (k r : ℕ) := Core k × Fin r
abbrev Labels {k r : ℕ} (P : Finset (Round k r)) :=
  (t : P) × (ReplacementGadget.graph {t.val.1}).edgeSet

variable {k r : ℕ} (P : Finset (Round k r))

noncomputable def graph : Multigraph (Vertex k) (Labels P) where
  ends e := e.2.val.out
  loopless e := by
    have h : (ReplacementGadget.graph {e.1.val.1}).Adj e.2.val.out.1 e.2.val.out.2 := by
      change s(e.2.val.out.1, e.2.val.out.2) ∈ (ReplacementGadget.graph {e.1.val.1}).edgeSet
      have projected : s(e.2.val.out.1, e.2.val.out.2) = e.2.val := e.2.val.out_eq
      rw [projected]
      exact e.2.property
    exact h.ne

theorem order : (graph P).order = 2*k+2 := by
  change Fintype.card (Option (Core k)) = _
  rw [Fintype.card_option, ZMod.card]

private theorem incident_iff (e : Labels P) (v : Vertex k) :
    (graph P).Incident v e ↔ v ∈ e.2.val :=
  Sym2.mem_iff.symm.trans (congrArg (fun p : Sym2 (Vertex k) => v ∈ p) e.2.val.out_eq).to_iff

private theorem unique_in_round (v : Vertex k) (t : P) :
    ∃! e : (ReplacementGadget.graph {t.val.1}).edgeSet, v ∈ e.val := by
  obtain ⟨y, adj, unique⟩ := single_perfect t.val.1 v
  refine ⟨⟨s(v,y), adj⟩, Sym2.mem_mk_left .., ?_⟩
  intro e he
  obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp he
  have vz : (ReplacementGadget.graph {t.val.1}).Adj v z := by
    change s(v,z) ∈ (ReplacementGadget.graph {t.val.1}).edgeSet
    rw [← hz]
    exact e.property
  exact Subtype.ext (hz.trans (congrArg (fun b => s(v,b)) (unique z vz)))

private theorem inject_round_at (v : Vertex k) : Function.Injective
    (fun e : (graph P).incidentEdges v => e.val.1) := by
  rintro ⟨⟨i,e⟩,he⟩ ⟨⟨j,f⟩,hf⟩ same
  change i = j at same
  subst j
  obtain ⟨h,_,uniq⟩ := unique_in_round P v i
  have e1 := (incident_iff P _ _).mp ((graph P).mem_incidentEdges.mp he)
  have f1 := (incident_iff P _ _).mp ((graph P).mem_incidentEdges.mp hf)
  obtain rfl : e = f := (uniq _ e1).trans (uniq _ f1).symm
  rfl

theorem regular : (graph P).Regular P.card := by
  intro v
  let project : (graph P).incidentEdges v → P := fun e => e.val.1
  have surjective : Function.Surjective project := by
    intro t
    obtain ⟨e, he, _⟩ := unique_in_round P v t
    exact ⟨⟨⟨t,e⟩, (graph P).mem_incidentEdges.mpr ((incident_iff P _ _).mpr he)⟩, rfl⟩
  simpa only [Multigraph.degree, Fintype.card_coe] using
    Fintype.card_congr (Equiv.ofBijective project ⟨inject_round_at P v, surjective⟩)

theorem factorization : (graph P).OneFactorization P.card := by
  classical
  let number : P ≃ Fin P.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  apply ((graph P).colorable_iff_oneFactorization_of_regular (regular P)).mp
  refine ⟨fun e => number e.1, ?_⟩
  intro v e f he hf same
  exact congrArg Subtype.val (@inject_round_at _ _ P v
    ⟨e,(graph P).mem_incidentEdges.mpr he⟩ ⟨f,(graph P).mem_incidentEdges.mpr hf⟩
    (number.injective same))

theorem joins_iff (e : Labels P) (u v : Vertex k) :
    (graph P).Joins u v e ↔ e.2.val = s(u,v) := by
  change e.2.val.out = (u,v) ∨ e.2.val.out = (v,u) ↔ _
  have eq : s(e.2.val.out.1,e.2.val.out.2) = e.2.val := e.2.val.out_eq
  conv_rhs => rw [← eq, Sym2.eq_iff]
  simp only [Prod.ext_iff]

private theorem round_of_join {e : Labels P} {u v : Vertex k} (h : (graph P).Joins u v e) :
    round u v = e.1.val.1 := by
  have pair := (joins_iff P e u v).mp h
  have adj : (ReplacementGadget.graph {e.1.val.1}).Adj u v := by
    change s(u,v) ∈ (ReplacementGadget.graph {e.1.val.1}).edgeSet
    rw [← pair]
    exact e.2.property
  exact mem_singleton.mp adj.2

theorem multiplicityLE : (graph P).MultiplicityLE r := by
  classical
  intro u v
  let F := (graph P).parallelEdges u v
  have inject : Function.Injective (fun e : F => e.val.1.val.2) := by
    rintro ⟨⟨i,e⟩,he⟩ ⟨⟨j,f⟩,hf⟩ same
    have a := (mem_filter.mp he).2
    have b := (mem_filter.mp hf).2
    have ij : i = j := Subtype.ext (Prod.ext ((round_of_join P a).symm.trans (round_of_join P b)) same)
    subst j
    have ef : e = f := Subtype.ext (((joins_iff P _ _ _).mp a).trans ((joins_iff P _ _ _).mp b).symm)
    subst f
    rfl
  simpa only [F, Multigraph.multiplicity, Fintype.card_coe, Fintype.card_fin] using
    Fintype.card_le_of_injective _ inject

theorem exists_join {i : Core k} {a : Fin r} (h : (i,a) ∈ P) {u v : Vertex k}
    (ne : u ≠ v) (hi : round u v = i) : ∃ e, (graph P).Joins u v e := by
  let t : P := ⟨(i,a),h⟩
  have adj : (ReplacementGadget.graph {t.val.1}).Adj u v := ⟨ne, mem_singleton.mpr hi⟩
  let e : Labels P := ⟨t, ⟨s(u,v), adj⟩⟩
  exact ⟨e, (joins_iff P _ _ _).mpr rfl⟩

/-- Every chosen copy of one round contributes an edge to every pair of that round. -/
theorem full_pair {i : Core k} (full : ∀ a : Fin r, (i,a) ∈ P) {u v : Vertex k}
    (ne : u ≠ v) (hi : round u v = i) : (graph P).multiplicity u v = r := by
  classical
  apply le_antisymm (multiplicityLE P u v)
  let edge (a : Fin r) : Labels P :=
    ⟨⟨(i,a),full a⟩, ⟨s(u,v), (show (ReplacementGadget.graph {i}).Adj u v from
      ⟨ne, mem_singleton.mpr hi⟩)⟩⟩
  let copy (a : Fin r) : (graph P).parallelEdges u v :=
    ⟨edge a, mem_filter.mpr ⟨mem_univ _, (joins_iff P _ _ _).mpr rfl⟩⟩
  have inj : Function.Injective copy :=
    fun _ _ he => congrArg (fun e : (graph P).parallelEdges u v => e.val.1.val.2) he
  simpa only [Multigraph.multiplicity, Fintype.card_coe, Fintype.card_fin] using
    Fintype.card_le_of_injective _ inj

end Overfull.V64.SharpRounds
