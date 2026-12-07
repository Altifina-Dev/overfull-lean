import Overfull.V64DetachmentCounts
import Overfull.V64CapacityAugmentation
import Overfull.V64SharpReplacementConnectivity
import Overfull.V64ReplacementDescent

/-! A binary vertex split retains all original edge labels and adds one
edge joining the new tips. Its whole vertex set is overfull, while every
proper odd subset satisfies the original degree bound. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} (D : Overfull.V64.Multigraph V E) [Fintype E] (z : V) (side : E → Bool)
local notation "A" => (univ : Finset E)
local notation "H" => D.detachVertex z A (side ∘ Subtype.val)

noncomputable def binarySplit : Overfull.V64.Multigraph (DetachedVertex z Bool) (Option A) :=
  (H).addCopy (.inr false) (.inr true) (by simp)

local notation "G" => D.binarySplit z side

theorem order_binarySplit [Fintype V] : (G).order = D.order + 1 := by
  change (H).order = _
  rw [order_detachVertex,Fintype.card_bool]
  have pos : 0 < D.order := Fintype.card_pos_iff.mpr ⟨z⟩
  omega

theorem edgeCount_binarySplit : Fintype.card (Option A) = Fintype.card E + 1 := by simp

theorem degree_binarySplit_old (u : {v : V // v ≠ z}) :
    (G).degree (.inl u) = D.degree u.val := by
  simp [binarySplit,D.degree_detachVertex_old_of_retained z A _ u (subset_univ _)]

def UsesBothSides : Prop := ∀ i, ∃ e, D.Incident z e ∧ side e = i

theorem degree_binarySplit_tip_le (both : D.UsesBothSides z side) (i : Bool) :
    (G).degree (.inr i) ≤ D.degree z := by
  let T := (D.incidentEdges z).filter fun e => side e = i
  have oldEq : (H).degree (.inr i) = T.card := by
    rw [degree_detachVertex_tip]
    apply card_bij (fun (e : A) _ => e.val)
    · intro e he
      simp only [mem_filter,mem_univ,true_and] at he
      obtain ⟨tag,h⟩ := he
      exact mem_filter.mpr ⟨D.mem_incidentEdges.mpr h,tag⟩
    · exact fun _ _ _ _ eq => Subtype.ext eq
    · intro e he
      obtain ⟨h,tag⟩ := mem_filter.mp he
      refine ⟨⟨e,mem_univ _⟩,?_,rfl⟩
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨tag,D.mem_incidentEdges.mp h⟩
  obtain ⟨e,inc,other⟩ := both (!i)
  have miss : e ∉ T := by
    intro he
    have same := (mem_filter.mp he).2
    cases i <;> simp_all
  have strict := card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).mpr
    ⟨e,D.mem_incidentEdges.mpr inc,miss⟩)
  change T.card < D.degree z at strict
  cases i <;> simpa [binarySplit,oldEq] using strict

theorem maxDegree_binarySplit [Fintype V] {d : ℕ} (both : D.UsesBothSides z side)
    (reg : D.Regular d) : (G).maxDegree = d := by
  apply le_antisymm
  · apply Finset.sup_le
    rintro (u | i) _
    · exact (D.degree_binarySplit_old z side u).le.trans_eq (reg u.val)
    · exact (D.degree_binarySplit_tip_le z side both i).trans_eq (reg z)
  · obtain ⟨e,_,_⟩ := both true
    have v : ∃ v : V, v ≠ z := by
      by_cases h : (D.ends e).1 = z
      · exact ⟨(D.ends e).2,fun eq => D.loopless e (h.trans eq.symm)⟩
      · exact ⟨_,h⟩
    obtain ⟨v,hv⟩ := v
    rw [← reg v,← D.degree_binarySplit_old z side ⟨v,hv⟩]
    apply degree_le_maxDegree

theorem multiplicityLE_binarySplit {r : ℕ} (rp : 0 < r) (cap : D.MultiplicityLE r) :
    (G).MultiplicityLE r := by
  have cross (u : {v : V // v ≠ z}) (i : Bool) :
      (H).multiplicity (.inl u) (.inr i) ≤ r := by
    rw [multiplicity_detachVertex_cross]
    apply le_trans _ (cap z u.val)
    apply card_le_card_of_injOn (fun (e : A) => e.val)
    · intro e he
      simp only [Finset.mem_coe,mem_filter,mem_univ,true_and] at he
      exact mem_filter.mpr ⟨mem_univ _,he.2⟩
    · exact Subtype.val_injective.injOn
  have symm (u v : DetachedVertex z Bool) : (H).multiplicity u v = (H).multiplicity v u := by
    unfold multiplicity
    congr 1
    ext e
    simp [parallelEdges,Joins,or_comm]
  rintro (u | i) (v | j)
  · simpa [binarySplit,D.multiplicity_detachVertex_old_of_retained z A _ u v (subset_univ _)] using cap u.val v.val
  · simpa [binarySplit] using cross u j
  · simpa [binarySplit,symm (.inr i) (.inl v)] using cross v i
  · simp [binarySplit,multiplicity_detachVertex_tips]
    split <;> omega

theorem connected_binarySplit [Fintype V] (conn : D.Connected) : (G).Connected := by
  apply ((G).connected_iff_edgePredicates).mpr
  refine ⟨⟨.inr false⟩,?_⟩
  intro P stable
  have tips : P (.inr false) ↔ P (.inr true) := stable none
  let p (v : V) := P (detachEnd z false v)
  have same (i : Bool) (v : V) : p v ↔ P (detachEnd z i v) := by
    by_cases h : v = z
    · subst v
      cases i <;> simp [p,detachEnd,tips]
    · simp [p,detachEnd,h]
  have old (e : E) : p (D.ends e).1 ↔ p (D.ends e).2 :=
    (same (side e) _).trans ((stable (some ⟨e,mem_univ _⟩)).trans (same (side e) _).symm)
  have connOld := (D.connected_iff_edgePredicates.mp conn).2 p old
  have project (v : DetachedVertex z Bool) : P v ↔ p (detachProjection z v) := by
    cases v with
    | inl v => simp [p,detachProjection,detachEnd,v.property]
    | inr i => simpa [detachEnd,detachProjection] using (same i z).symm
  exact fun u v => (project u).trans ((connOld _ _).trans (project v).symm)

end Overfull.V64.Multigraph
