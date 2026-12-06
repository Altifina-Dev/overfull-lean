import Overfull.V64SharpConnectedRounds
import Overfull.V64SharpSpokes
import Overfull.V64SharpBundleCover
import Overfull.V64ReplacementDescent
import Overfull.V64ReplacementColoring

/-! The regular sharpness example for every even order at least 5q.
Replacing the five outer vertices, one at a time, removes all uncovered
heavy spokes. The last replacement can absorb any additional even order. -/

namespace Overfull.V64.SharpExpansion

open Finset
open scoped Classical

structure FiniteGraph where
  Vertex : Type
  Edge : Type
  [finiteV : Fintype Vertex]
  [finiteE : Fintype Edge]
  graph : Multigraph Vertex Edge

attribute [instance] FiniteGraph.finiteV FiniteGraph.finiteE

noncomputable def FiniteGraph.replaced (T : FiniteGraph) {W F : Type} [Fintype W] [Fintype F]
    (L : Multigraph W F) (x : T.Vertex) (z : W) (pairing : T.graph.incidentEdges x ≃ L.incidentEdges z) :
    FiniteGraph :=
  { Vertex := Multigraph.ReplacementVertex x z
    Edge := T.Edge ⊕ L.inducedEdges (univ.erase z)
    graph := T.graph.replaceVertex L x z pairing }

private structure Stage (T : FiniteGraph) (n t D r : ℕ) : Prop where
  order_eq : T.graph.order = n
  reg : T.graph.Regular D
  connected : T.graph.Connected
  cover : T.graph.PerfectMatchingCover 2 (2*D)
  upper : T.graph.Colorable (D+1)
  lower : ¬ T.graph.Colorable D
  heavy : ∃ X : Finset T.Vertex, X.card = t ∧ CoversHeavy T.graph r X
  full : r < D → t < 5 → ∃ a b : T.Vertex, a ≠ b ∧ T.graph.multiplicity a b = r

private theorem start {D r : ℕ} (hD : 3 ≤ D) (hr : 0 < r) :
    ∃ T : FiniteGraph, Stage T 10 5 D r := by
  classical
  let c := SharpPetersen.spokeWeights D
  let G := SharpPetersen.graph c
  have d : SharpPetersen.degree c = D := SharpPetersen.spokeDegree hD
  have chi : G.chromaticIndex = D+1 := (SharpPetersen.chromaticIndex c).trans (congrArg (· + 1) d)
  let outer := (univ : Finset (Fin 5)).image (fun i => (false,i))
  let T : FiniteGraph := {Vertex := PetersenVertex, Edge := SharpPetersen.Edge c, graph := G}
  refine ⟨T, ?_, ?_, SharpPetersen.connected c, ?_,
    G.colorable_of_chromaticIndex_le chi.le, ?_, ?_, by omega⟩
  · change Fintype.card PetersenVertex = 10
    decide
  · simpa only [d] using SharpPetersen.regular c
  · simpa only [d] using SharpPetersen.doubleCover c
  · intro h
    have := G.chromaticIndex_le_of_colorable h
    omega
  · refine ⟨outer, ?_, ?_⟩
    · have inj : Function.Injective (fun i : Fin 5 => (false,i)) := fun _ _ h => congrArg Prod.snd h
      simp [outer, card_image_of_injective _ inj]
    · intro u v heavy
      obtain ⟨i,h | h⟩ := SharpPetersen.heavy_spoke D u v (lt_of_le_of_lt hr heavy)
      · exact Or.inl (mem_image.mpr ⟨i,mem_univ _,h.1.symm⟩)
      · exact Or.inr (mem_image.mpr ⟨i,mem_univ _,h.2.symm⟩)

private theorem replace {T : FiniteGraph} {n t D r k : ℕ} (s : Stage T n (t+1) D r)
    (hD : 3 ≤ D) (hr : 0 < r) (cap : D ≤ r*(2*k+1)) :
    ∃ U : FiniteGraph, Stage U (n+2*k) t D r := by
  classical
  obtain ⟨X,size,heavy⟩ := s.heavy
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < X.card)
  obtain ⟨P,_,regL,factor,bound,connected,full⟩ := SharpRounds.gadget hr hD cap
  let L := SharpRounds.graph P
  let R := T.graph
  let pairing : R.incidentEdges x ≃ L.incidentEdges none :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, Fintype.card_coe]
      exact (s.reg x).trans (regL none).symm)
  let S := R.replaceVertex L x none pairing
  obtain ⟨Y,ycard,newCover⟩ := cover_replaceVertex R L heavy bound hx none pairing
  let U := T.replaced L x none pairing
  refine ⟨U, ?_, R.regular_replaceVertex L x none pairing s.reg regL,
    R.connected_replaceVertex L x none pairing s.connected connected,
    R.perfectMatchingCover_replaceVertex L x none pairing s.cover factor,
    R.colorable_replaceVertex L x none pairing s.upper factor,
    fun h => s.lower (R.colorable_of_replaceVertex L x none pairing (by omega) factor h),
    ⟨Y,Nat.succ.inj (ycard.trans size),newCover⟩, ?_⟩
  · have sizeL : L.order = 2*k+2 := SharpRounds.order P
    have sizeR : R.order = n := s.order_eq
    have order := R.order_replaceVertex L x none pairing
    rw [sizeR,sizeL] at order
    exact order.trans (by omega)
  · intro strict _
    have kp : 0 < k := by
      by_contra! zero
      have eq : k = 0 := by omega
      simp [eq] at cap
      omega
    obtain ⟨a,b,distinct,equal⟩ := full strict kp
    let a' : {u : ReplacementGadget.Vertex k // u ≠ none} := ⟨some a,by simp⟩
    let b' : {u : ReplacementGadget.Vertex k // u ≠ none} := ⟨some b,by simp⟩
    refine ⟨.inr a', .inr b', ?_, (R.multiplicity_replaceVertex_right L x none pairing a' b').trans equal⟩
    exact fun eq => distinct (Option.some.inj (congrArg Subtype.val (Sum.inr.inj eq)))

/-- For every even n at least 5q, there exists a connected regular feasible
multigraph of the prescribed exact order and chromatic index D+1. If r < D,
its maximum multiplicity is exactly r. -/
theorem regular_even {D r n : ℕ} (hD : 3 ≤ D) (hr : 0 < r) (hn : Even n)
    (large : 5 * evenOrder D r hr ≤ n) :
    ∃ T : FiniteGraph, T.graph.order = n ∧ T.graph.Connected ∧ T.graph.Regular D ∧
      T.graph.Feasible D ∧ T.graph.maxDegree = D ∧ T.graph.MultiplicityLE r ∧
      T.graph.chromaticIndex = D+1 ∧
      (r < D → ∃ x y : T.Vertex, x ≠ y ∧ T.graph.multiplicity x y = r) := by
  classical
  let q := evenOrder D r hr
  let a := (q-2)/2
  let b := (n-5*q)/2
  have qmin : 2 ≤ q := evenOrder_two_le D hr
  obtain ⟨u,hu⟩ := evenOrder_even D hr
  change q = u+u at hu
  change 5*q ≤ n at large
  have qa : q = 2*a+2 := by dsimp [a]; omega
  have cap : D ≤ r*(2*a+1) := by
    have h := evenOrder_capacity D hr
    change D ≤ r*(q-1) at h
    simpa only [show q-1 = 2*a+1 by omega] using h
  have cap' : D ≤ r*(2*(a+b)+1) := cap.trans (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨T₀,s₀⟩ := start hD hr
  obtain ⟨T₁,s₁⟩ := replace (t := 4) s₀ hD hr cap
  obtain ⟨T₂,s₂⟩ := replace (t := 3) s₁ hD hr cap
  obtain ⟨T₃,s₃⟩ := replace (t := 2) s₂ hD hr cap
  obtain ⟨T₄,s₄⟩ := replace (t := 1) s₃ hD hr cap
  obtain ⟨T,s⟩ := replace (t := 0) s₄ hD hr cap'
  obtain ⟨M,perfect,twice⟩ := s.cover
  have feasible := T.graph.feasible_of_matchingCover (t := 2) (by decide)
    ⟨M,fun j => (perfect j).1,twice⟩
  refine ⟨T, ?_, s.connected, s.reg, feasible, ?_, ?_, ?_, fun h => s.full h (by decide)⟩
  · rw [s.order_eq]
    obtain ⟨w,hw⟩ := hn
    dsimp only [b]
    omega
  · obtain ⟨v⟩ := s.connected.1
    apply le_antisymm (Finset.sup_le (fun u _ => (s.reg u).le))
    exact (s.reg v).symm.le.trans (Finset.le_sup (mem_univ v))
  · obtain ⟨X,zero,heavy⟩ := s.heavy
    have eq := card_eq_zero.mp zero
    intro a b
    by_contra! h
    simpa only [eq,notMem_empty,false_or] using heavy a b h
  · have upper := T.graph.chromaticIndex_le_of_colorable s.upper
    have lower : ¬ T.graph.chromaticIndex ≤ D := fun h => s.lower (T.graph.colorable_of_chromaticIndex_le h)
    omega

end Overfull.V64.SharpExpansion
