import Overfull.V64GeneralClassCommonEdgeSharp

/-! Proposition 11.6(1) with a single order threshold, and the sharp
two-obstruction examples for every sufficiently large ratio Δ/r. -/

namespace Overfull.V64

open Finset SharpExpansion Multigraph
open scoped Classical

private theorem sharp_endpoint_scale {c : ℝ} (c1 : c < 1) (N : ℕ) :
    ∃ L : ℕ, ∀ {D r : ℕ} (hr : 0 < r), L*r ≤ D →
    70*r < D ∧ N ≤ 4*evenOrder D r hr+2 ∧
    (r:ℝ)*(4*evenOrder D r hr+2:ℕ) ≤ (5-c)*D := by
  obtain ⟨k,hk⟩ := exists_nat_gt (14/(1-c))
  let L := max (max N 71) k
  refine ⟨L,?_⟩
  intro D r hr large
  let q := evenOrder D r hr
  have nL : N ≤ L := (le_max_left N 71).trans (le_max_left _ _)
  have dL : 71 ≤ L := (le_max_right N 71).trans (le_max_left _ _)
  have kL : k ≤ L := le_max_right _ _
  have capacity : D ≤ r*(q-1) := evenOrder_capacity D hr
  have lower : L ≤ q-1 := Nat.le_of_mul_le_mul_right (large.trans (by rwa [Nat.mul_comm])) hr
  have plenty := (Nat.mul_le_mul_right r dL).trans large
  refine ⟨by omega,by omega,?_⟩
  have kr : (k:ℝ)*r ≤ D := by exact_mod_cast (Nat.mul_le_mul_right r kL).trans large
  have rpos : (0:ℝ) < r := by exact_mod_cast hr
  have free := mul_le_mul_of_nonneg_left kr (by linarith : 0 ≤ 1-c)
  have kBig := (div_lt_iff₀ (by linarith : 0 < 1-c)).mp hk
  have margin := mul_lt_mul_of_pos_right kBig rpos
  have pred : (q:ℝ)*r < D+3*r := by exact_mod_cast evenOrder_predecessor D hr
  change (r:ℝ)*((4*q+2:ℕ):ℝ) ≤ _
  push_cast
  nlinarith only [free,margin,pred]

theorem two_nine_sets_of_edmonds (edmonds : EdmondsMatchingPolytopeTheorem)
    (eight : PlantholtEight) (nine : PlantholtTipnisNine) (ten : PlantholtTipnisTen)
    {c : ℝ} (cp : 0 < c) (c1 : c < 1) :
    ∃ N L : ℕ, 0 < N ∧
      (∀ {D r : ℕ} (hr : 0 < r) {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E},
        N ≤ G.order → 0 < D → G.Feasible D → G.MultiplicityLE r → (r:ℝ)*G.order ≤ (5-c)*D → ¬ G.Colorable D →
        G.GeneralStructure D ∧ (∀ e, e ∈ G.commonCriticalEdges D ↔ (G.onEdges (univ.erase e)).Colorable D) ∧
        ∀ X : Fin 4 → Finset V, G.TightFamily D X →
          let I := interiorCopies (G := G) X
          let K := G.commonCriticalEdges D
          2*evenOrder D r hr*D-3*r+1 ≤ K.card ∧
          I ⊆ K ∧
          ∃ C A : Finset V, C.card = 4 ∧ Disjoint (univ.biUnion X) C ∧
            (A.card = 1 ∨ A.card = 2) ∧ Disjoint (univ.biUnion X ∪ C) A ∧
            (∀ S, G.MinimalObstruction D S ↔ ∃ v ∈ A, S = (insert v (univ.biUnion X ∪ C),
              G.inducedEdges (insert v (univ.biUnion X ∪ C)))) ∧
            (A.card = 1 → (K \ I).card = 4*D) ∧
            (A.card = 2 → ∃ h, 1 ≤ h ∧ h ≤ 3*r-1 ∧ (K \ I).card+h = 4*D)) ∧
      (∀ {D r : ℕ} (hr : 0 < r), L*r ≤ D →
        let q := evenOrder D r hr
        ∃ (T : FiniteGraph) (z w : T.Vertex), T.graph.order = 4*q+2 ∧ N ≤ T.graph.order ∧
          (r:ℝ)*T.graph.order ≤ (5-c)*D ∧ T.graph.Feasible D ∧ T.graph.maxDegree = D ∧ T.graph.MultiplicityLE r ∧
          ¬ T.graph.Colorable D ∧ z ≠ w ∧
          T.graph.MinimalObstruction D (univ.erase z,T.graph.inducedEdges (univ.erase z)) ∧
          T.graph.MinimalObstruction D (univ.erase w,T.graph.inducedEdges (univ.erase w)) ∧
          T.graph.commonCriticalEdges D = T.graph.inducedEdges ((univ.erase z).erase w) ∧
          (T.graph.commonCriticalEdges D).card = 2*q*D-3*r+1 ∧
          ∀ X : Fin 4 → Finset T.Vertex, T.graph.TightFamily D X →
            (T.graph.commonCriticalEdges D \ interiorCopies (G := T.graph) X).card = 4*D-3*r+1) := by
  classical
  obtain ⟨N,pos,general⟩ := general_structure_of_edmonds edmonds eight nine ten c cp c1
  obtain ⟨M,_,scale⟩ := general_class_scale cp 71
  obtain ⟨L,sharpScale⟩ := sharp_endpoint_scale c1 (max N M)
  refine ⟨max N M,L,pos.trans_le (le_max_left _ _),?_,?_⟩
  · intro D r hr V E _ _ G big hd feasible cap dense bad
    have cls := general hr ((le_max_left _ _).trans big) hd feasible cap bad dense
    have room := (scale hr ((le_max_right _ _).trans big) dense).1
    refine ⟨cls,fun e => mem_commonCriticalEdges e,?_⟩
    intro X family I K
    have bounds := critical_common_edge_bounds hr (by omega) feasible cap bad cls X family
    refine ⟨bounds.1,?_,bounds.2⟩
    intro e he
    obtain ⟨i,_,hit⟩ := mem_biUnion.mp he
    exact (mem_commonCriticalEdges e).mpr (common_interior_edge cls family i hit)
  · intro D r hr large q
    obtain ⟨room,big,dense⟩ := sharpScale hr large
    obtain ⟨T,_,sharp,give⟩ := sharpness_prescribed_attachments (t := 1) hr (by decide) (by omega : 4*r ≤ D)
    obtain ⟨z,w,_,ne,_,_,_,deleted,count⟩ := give rfl
    have size : T.graph.order = 4*q+2 := by simpa [q,Nat.add_assoc] using sharp.order_eq
    have bad : ¬ T.graph.Colorable D := fun col =>
      (deleted z (Or.inl rfl)).2 (T.graph.colorable_inducedOn col _)
    have order : Fintype.card T.Vertex = 4*q+2 := size
    have cls := general hr ((le_max_left _ _).trans (order ▸ big)) (by omega) sharp.feasible sharp.cap bad (order ▸ dense)
    obtain ⟨mz,mw,_,sets,total,survive⟩ := sharp_common_endpoint hr room sharp.feasible sharp.cap bad cls size z w ne
      (fun v hv => (deleted v hv).2) count
    exact ⟨T,z,w,size,size ▸ big,size ▸ dense,sharp.feasible,sharp.maximum,sharp.cap,bad,ne,mz,mw,sets,total,survive⟩

end Overfull.V64
