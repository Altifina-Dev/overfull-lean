import Overfull.V64ContractionGluing
import Overfull.V64ApplicationsScaling

/-! Fixed lifts of perfect matchings through any number of disjoint regular
tight interiors. Every lifted label has a single parent independent of the
matching or of the indexed family being lifted. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V W E : Type*} [Fintype V] [Fintype E] (G : Overfull.V64.Multigraph V E) (π : V → W)
local notation "Q" => G.contract π
local notation "B" => vertexFiber π

theorem regular_contract {d : ℕ} (hG : G.Feasible d) (reg : G.Regular d)
    (tight : ∀ w : W, G.Tight d (B w)) : (Q).Regular d := by
  intro w
  have localCount := G.contracted_degree_deficiency π hG tight w
  have degrees (v : V) : G.degree v = d := reg v
  simpa [degrees] using localCount

/-- Local bijections guarantee that inverse images of perfect matchings are perfect. -/
structure MatchingLift where
  parent : E → G.SurvivingEdge π
  surviving : ∀ e : G.SurvivingEdge π, parent e.val = e
  star : (v : V) → G.incidentEdges v ≃ (Q).incidentEdges (π v)
  star_parent : ∀ (v : V) (e : G.incidentEdges v), (star v e).val = parent e.val

section Pullback
variable {G π}
omit [Fintype V]

noncomputable def MatchingLift.lift (m : G.MatchingLift π) (M : Finset (G.SurvivingEdge π)) :
    Finset E := univ.filter fun e => m.parent e ∈ M

theorem MatchingLift.mem_lift (m : G.MatchingLift π) (M : Finset (G.SurvivingEdge π)) (e : E) :
    e ∈ m.lift M ↔ m.parent e ∈ M := by simp [MatchingLift.lift]

theorem MatchingLift.isPerfectMatching (m : G.MatchingLift π) {M : Finset (G.SurvivingEdge π)}
    (hM : (Q).IsPerfectMatching M) : G.IsPerfectMatching (m.lift M) := by
  constructor
  · intro v e f he hf ae af
    let i : G.incidentEdges v := ⟨e,G.mem_incidentEdges.mpr ae⟩
    let j : G.incidentEdges v := ⟨f,G.mem_incidentEdges.mpr af⟩
    have member (k : G.incidentEdges v) (hk : k.val ∈ m.lift M) : (m.star v k).val ∈ M :=
      (m.star_parent v k).symm ▸ ((m.mem_lift M k.val).mp hk)
    have eq := hM.1 (member i he) (member j hf)
      ((Q).mem_incidentEdges.mp (m.star v i).property) ((Q).mem_incidentEdges.mp (m.star v j).property)
    exact congrArg (fun t : G.incidentEdges v => t.val) ((m.star v).injective (Subtype.ext eq))
  · intro v
    obtain ⟨e,he,inc⟩ := hM.2 (π v)
    let t : (Q).incidentEdges (π v) := ⟨e,(Q).mem_incidentEdges.mpr inc⟩
    let f := (m.star v).symm t
    have eq : m.parent f.val = e :=
      (m.star_parent v f).symm.trans (congrArg Subtype.val ((m.star v).apply_symm_apply t))
    exact ⟨f.val,(m.mem_lift M f.val).mpr (eq ▸ he),G.mem_incidentEdges.mp f.property⟩

theorem MatchingLift.perfectMatchingCover (m : G.MatchingLift π) {t k : ℕ}
    (cover : (Q).PerfectMatchingCover t k) : G.PerfectMatchingCover t k := by
  obtain ⟨M,perfect,occurs⟩ := cover
  refine ⟨fun i => m.lift (M i),fun i => m.isPerfectMatching (perfect i),fun e => ?_⟩
  convert occurs (m.parent e) using 1
  congr 1
  ext i
  simp [m.mem_lift]

end Pullback

theorem exists_matchingLift {d : ℕ} (hG : G.Feasible d) (reg : G.Regular d)
    (tight : ∀ w : W, G.Tight d (B w)) (interiors : ∀ w, (G.inducedOn (B w)).Colorable d) :
    Nonempty (G.MatchingLift π) := by
  let p (w : W) := Classical.choice (G.exists_boundaryPairing _ hG (tight w) (interiors w))
  have qreg := G.regular_contract π hG reg tight
  let boundary (w : W) : G.boundaryEdges (B w) ≃ Fin d := Equiv.ofBijective (p w).boundary
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨(p w).boundary.injective, by
      rw [Fintype.card_congr (G.fiberBoundaryEquiv π w)]
      simpa only [Fintype.card_coe,Fintype.card_fin,degree] using qreg w⟩)
  let factors (w : W) := (boundary w).symm.trans (G.fiberBoundaryEquiv π w)
  let σ (w : W) (i : Fin d) : G.SurvivingEdge π := (factors w i).val
  let parent := G.glueLabels π p id σ
  have agree (w : W) (a : G.boundaryEdges (B w)) :
      σ w ((p w).boundary a) = id ((G.fiberBoundaryEquiv π w) a).val := by
    change ((G.fiberBoundaryEquiv π w) ((boundary w).symm (boundary w a))).val = _
    rw [Equiv.symm_apply_apply]
    rfl
  let palette (v : V) : G.incidentEdges v ≃ Fin d :=
    Equiv.ofBijective ((p (π v)).palette ⟨v,mem_vertexFiber.mpr rfl⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨((p (π v)).palette _).injective,by simpa only [Fintype.card_coe,Fintype.card_fin,degree] using reg v⟩)
  refine ⟨⟨parent, G.glueLabels_surviving π p id σ,fun v => (palette v).trans (factors (π v)), ?_⟩⟩
  intro v e
  exact (G.glueLabels_incident π p id σ agree (G.mem_incidentEdges.mp e.property)).symm

end Overfull.V64.Multigraph
