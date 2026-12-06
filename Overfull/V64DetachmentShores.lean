import Overfull.V64DetachmentCounts

/-! Old shores avoiding the split vertex retain their induced edge labels
under detachment, even when some incident labels of the split vertex are removed. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E I : Type*} (z : V)

noncomputable def detachedLiftSet (I : Type*) (X : Finset V) : Finset (DetachedVertex z I) :=
  (X.subtype (· ≠ z)).map .inl

@[simp] theorem inl_mem_detachedLiftSet (I : Type*) (X : Finset V) (x : {v : V // v ≠ z}) :
    Sum.inl x ∈ detachedLiftSet z I X ↔ x.val ∈ X := by simp [detachedLiftSet]

@[simp] theorem inr_notMem_detachedLiftSet (I : Type*) (X : Finset V) (i : I) :
    Sum.inr i ∉ detachedLiftSet z I X := by simp [detachedLiftSet]

theorem card_detachedLiftSet (I : Type*) (X : Finset V) (away : z ∉ X) :
    (detachedLiftSet z I X).card = X.card := by
  rw [detachedLiftSet,card_map,card_subtype,filter_eq_self.mpr]
  exact fun _ hx eq => away (eq ▸ hx)

theorem detachedLiftSet_subset_old [Fintype V] (I : Type*) (X : Finset V) :
    detachedLiftSet z I X ⊆ detachedOld z I := by
  rintro (v | i) h
  · simp [detachedOld]
  · exact (inr_notMem_detachedLiftSet z I X i h).elim

theorem disjoint_detachedLiftSet (I : Type*) {X Y : Finset V} (h : Disjoint X Y) :
    Disjoint (detachedLiftSet z I X) (detachedLiftSet z I Y) := by
  apply disjoint_left.mpr
  rintro (v | i) hx hy
  · exact disjoint_left.mp h ((inl_mem_detachedLiftSet ..).mp hx) ((inl_mem_detachedLiftSet ..).mp hy)
  · exact inr_notMem_detachedLiftSet z I X i hx

variable (G : Overfull.V64.Multigraph V E) (A : Finset E) (assign : A → I)
local notation "H" => G.detachVertex z A assign

private theorem mem_detachEnd_lift (X : Finset V) (away : z ∉ X) (i : I) (v : V) :
    detachEnd z i v ∈ detachedLiftSet z I X ↔ v ∈ X := by
  by_cases eq : v = z <;> simp [detachEnd,eq,away]

theorem inducedEdgeCount_detachedLiftSet [Fintype V] [Fintype E] {X : Finset V} (away : z ∉ X)
    (retain : G.inducedEdges (univ.erase z) ⊆ A) :
    (H).inducedEdgeCount (detachedLiftSet z I X) = G.inducedEdgeCount X := by
  have hit (e : A) : e ∈ (H).inducedEdges (detachedLiftSet z I X) ↔ e.val ∈ G.inducedEdges X := by
    simp [detachVertex,mem_detachEnd_lift z X away]
  apply card_bij (fun (e : A) _ => e.val)
  · exact fun e he => (hit e).mp he
  · exact fun _ _ _ _ eq => Subtype.ext eq
  · intro e he
    obtain ⟨hl,hr⟩ := G.mem_inducedEdges.mp he
    have old {v : V} (hv : v ∈ X) : v ∈ (univ.erase z) :=
      mem_erase.mpr ⟨fun eq => away (eq ▸ hv),mem_univ _⟩
    let b : A := ⟨e,retain (G.mem_inducedEdges.mpr ⟨old hl,old hr⟩)⟩
    exact ⟨b,(hit b).mpr he,rfl⟩

theorem tight_detachedLiftSet [Fintype V] [Fintype E] {d : ℕ} {X : Finset V} (away : z ∉ X)
    (retain : G.inducedEdges (univ.erase z) ⊆ A) (tight : G.Tight d X) : (H).Tight d (detachedLiftSet z I X) := by
  simpa only [Tight,card_detachedLiftSet z I X away, inducedEdgeCount_detachedLiftSet z G A assign away retain] using tight

end Overfull.V64.Multigraph
