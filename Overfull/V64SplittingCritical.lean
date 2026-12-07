import Overfull.V64ApplicationsSplitting
import Overfull.V64Main
import Overfull.V64Reindex

/-! The vertex-splitting corollary from the prescribed-degree version
of Theorem 1.1. Every single-edge deletion satisfies all odd-set bounds. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] (D : Overfull.V64.Multigraph V E) (z : V) (side : E → Bool)
local notation "A" => (univ : Finset E)
local notation "H" => D.detachVertex z A (side ∘ Subtype.val)
local notation "G" => D.binarySplit z side

theorem even_proper_shore_slack {d : ℕ} (reg : D.Regular d) (conn : D.Connected)
    {Y : Finset V} (even : Even Y.card) (inh : Y.Nonempty) (proper : Y ≠ univ) :
    2 * D.inducedEdgeCount Y + 2 ≤ d * Y.card := by
  have degrees (v : V) : D.degree v = d := reg v
  have eq := D.sum_degree_shore Y
  simp only [degrees,sum_const,nsmul_eq_mul,Nat.cast_id] at eq
  obtain ⟨e,he⟩ := conn.2 Y inh proper
  have pos := card_pos.mpr (show (D.boundaryEdges Y).Nonempty from
    ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
  obtain ⟨k,hk⟩ := even
  rw [hk,Nat.add_mul] at eq
  rw [Nat.mul_comm d,hk,Nat.add_mul]
  omega

private theorem collapse_shore {X : Finset (DetachedVertex z Bool)}
    (both : ∀ i, Sum.inr i ∈ X) :
    ∃ Y : Finset V, Y.Nonempty ∧ Y.card + 1 = X.card ∧
      (X ≠ univ → Y ≠ univ) ∧ (H).inducedEdgeCount X = D.inducedEdgeCount Y := by
  let Y := X.image (detachProjection z)
  have tips := both false
  have origin : z ∈ Y := mem_image.mpr ⟨.inr false,tips,rfl⟩
  have placed (i : Bool) (v : V) : detachEnd z i v ∈ X ↔ v ∈ Y := by
    constructor
    · intro h
      exact mem_image.mpr ⟨_,h,project_detachEnd z i v⟩
    · intro hv
      obtain ⟨a,ha,eq⟩ := mem_image.mp hv
      cases a with
      | inl a =>
        change a.val = v at eq
        subst v
        simpa [detachEnd,a.property] using ha
      | inr j =>
        change z = v at eq
        subst v
        simpa [detachEnd] using both i
  have inj : Function.Injective (detachEnd z false) := by
    intro a b eq
    exact (project_detachEnd z false a).symm.trans
      ((congrArg (detachProjection z) eq).trans (project_detachEnd z false b))
  have notTip : Sum.inr true ∉ Y.image (detachEnd z false) := by
    rintro h
    obtain ⟨v,_,eq⟩ := mem_image.mp h
    by_cases hz : v = z <;> simp [detachEnd,hz] at eq
  have repr : X = insert (Sum.inr true) (Y.image (detachEnd z false)) := by
    ext t
    constructor
    · intro h
      cases t with
      | inl a =>
        exact mem_insert_of_mem (mem_image.mpr ⟨a.val,mem_image.mpr ⟨.inl a,h,rfl⟩,
          by simp [detachEnd,a.property]⟩)
      | inr i =>
        cases i
        · exact mem_insert_of_mem (mem_image.mpr ⟨z,origin,by simp [detachEnd]⟩)
        · exact mem_insert_self ..
    · intro h
      rcases mem_insert.mp h with rfl | h
      · exact both true
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
        exact (placed false v).mpr hv
  refine ⟨Y,⟨z,origin⟩,by rw [repr,card_insert_of_notMem notTip,card_image_of_injective _ inj],?_,?_⟩
  · intro proper full
    apply proper
    apply eq_univ_iff_forall.mpr
    rintro (v | i)
    · simpa [detachEnd,v.property] using (placed false v.val).mpr (full ▸ mem_univ _)
    · exact both i
  · apply card_bij (fun (e : A) _ => e.val)
    · intro e he
      obtain ⟨a,b⟩ := (H).mem_inducedEdges.mp he
      exact D.mem_inducedEdges.mpr ⟨(placed (side e.val) _).mp a,(placed (side e.val) _).mp b⟩
    · exact fun _ _ _ _ eq => Subtype.ext eq
    · intro e he
      obtain ⟨a,b⟩ := D.mem_inducedEdges.mp he
      exact ⟨⟨e,mem_univ _⟩,(H).mem_inducedEdges.mpr ⟨(placed (side e) _).mpr a,(placed (side e) _).mpr b⟩,rfl⟩

theorem split_no_proper_overfull {d : ℕ} (reg : D.Regular d) (conn : D.Connected)
    (factor : D.OneFactorization d) {X : Finset (DetachedVertex z Bool)}
    (odd : Odd X.card) (proper : X ≠ univ) : 2*(G).inducedEdgeCount X ≤ d*(X.card-1) := by
  have color : (H).Colorable d := D.colorable_detachVertex z A _ ⟨factor.choose,factor.choose_spec.1⟩
  rw [binarySplit,inducedEdgeCount_addCopy]
  split_ifs with both
  · obtain ⟨Y,inh,size,ne,count⟩ := D.collapse_shore z side (X := X) (by rintro (_|_); exact both.1; exact both.2)
    have parity : Even Y.card := by
      obtain ⟨k,hk⟩ := odd
      exact ⟨k,by omega⟩
    have h := D.even_proper_shore_slack reg conn parity inh (ne proper)
    rw [count,← size]
    simpa [Nat.mul_add] using h
  · simpa using (H).noOverfull_of_colorable color X odd

private theorem split_total {d : ℕ} (reg : D.Regular d) :
    2 * Fintype.card E = d * ((G).order - 1) := by
  have deg (v : V) : D.degree v = d := reg v
  rw [order_binarySplit,Nat.add_sub_cancel]
  simpa [order,deg,Nat.mul_comm] using D.sum_degree.symm

theorem binarySplit_not_colorable {d : ℕ} (dp : 0 < d) (factor : D.OneFactorization d) :
    ¬ (G).Colorable d := by
  have reg := D.regular_of_oneFactorization factor
  have even := D.even_order_of_regular_noOverfull dp reg
    (D.noOverfull_of_colorable ⟨factor.choose,factor.choose_spec.1⟩)
  have odd : Odd (G).order := by rw [order_binarySplit]; exact even.add_one
  intro color
  have bound := (G).noOverfull_of_colorable color univ (by simpa [order] using odd)
  rw [(G).inducedEdgeCount_univ,card_univ] at bound
  change 2*Fintype.card (Option A) ≤ d*((G).order-1) at bound
  rw [edgeCount_binarySplit,← D.split_total z side reg] at bound
  omega

omit [Fintype V] in
theorem inducedEdgeCount_onEdges_le (S : Finset E) (X : Finset V) :
    (D.onEdges S).inducedEdgeCount X ≤ D.inducedEdgeCount X := by
  rw [D.inducedEdgeCount_onEdges]
  exact card_le_card inter_subset_right

theorem split_deletion_feasible {d : ℕ} (both : D.UsesBothSides z side) (reg : D.Regular d)
    (conn : D.Connected) (factor : D.OneFactorization d) (e : Option A) :
    ((G).onEdges (univ.erase e)).Feasible d := by
  constructor
  · intro u
    have bound := ((G).degree_le_maxDegree u).trans_eq (D.maxDegree_binarySplit z side both reg)
    apply le_trans _ bound
    apply card_le_card_of_injOn (fun f : (univ : Finset (Option A)).erase e => f.val)
    · intro f hi
      exact (G).mem_incidentEdges.mpr (((G).onEdges (univ.erase e)).mem_incidentEdges.mp hi)
    · exact Subtype.val_injective.injOn
  · intro X odd
    by_cases all : X = univ
    · subst X
      rw [inducedEdgeCount_univ,card_univ,Fintype.card_coe,card_erase_of_mem (mem_univ e),card_univ,edgeCount_binarySplit]
      exact (D.split_total z side reg).le
    · exact (Nat.mul_le_mul_left 2 ((G).inducedEdgeCount_onEdges_le (univ.erase e) X)).trans
        (D.split_no_proper_overfull z side reg conn factor odd all)

omit [Fintype V] in
theorem cap_onEdges {r : ℕ} (cap : D.MultiplicityLE r) (S : Finset E) :
    (D.onEdges S).MultiplicityLE r := by
  intro u v
  apply le_trans _ (cap u v)
  apply card_le_card_of_injOn (fun e : S => e.val)
  · intro e he
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
  · exact Subtype.val_injective.injOn

end Overfull.V64.Multigraph

namespace Overfull.V64

open Finset
open scoped Classical

/-- Corollary 12.2, with a threshold independent of edge multiplicity. -/
theorem vertex_splitting_of_prescribedDegree (characterization : PrescribedDegreeColoring) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ (V E : Type) [Fintype V] [Fintype E] (D : Multigraph V E)
      (z : V) (side : E → Bool) (r d : ℕ), 0 < r → n₀ ≤ D.order + 1 →
        D.Connected → D.Regular d → D.MultiplicityLE r → D.OneFactorization d →
        r * (2 * (D.order/8) - 1) < d → D.UsesBothSides z side → (D.binarySplit z side).Critical d := by
  obtain ⟨N,Np,color⟩ := characterization
  refine ⟨N,Np,?_⟩
  intro V E _ _ D z side r d rp size conn reg cap factor threshold both
  let G := D.binarySplit z side
  have ord : G.order = D.order + 1 := D.order_binarySplit z side
  refine ⟨D.connected_binarySplit z side conn,D.maxDegree_binarySplit z side both reg,
    D.binarySplit_not_colorable z side (Nat.zero_lt_of_lt threshold) factor,?_⟩
  intro e
  let S := (univ.erase e)
  let J := G.onEdges S
  let i := Fintype.equivFinOfCardEq ord
  let j := Fintype.equivFin S
  have capJ := G.cap_onEdges (D.multiplicityLE_binarySplit z side rp cap) S
  have feasibleJ := D.split_deletion_feasible z side both reg conn factor e
  have out := (J.reindex_colorable i j).mp (color r (D.order+1) (Fintype.card S) d rp size
    (J.reindex i j) (J.reindex_cap i j capJ) (J.reindex_feasible i j feasibleJ) (by simpa using threshold))
  convert out using 5

end Overfull.V64
