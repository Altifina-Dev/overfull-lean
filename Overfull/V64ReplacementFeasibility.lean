import Overfull.V64VertexReplacement
import Mathlib.Data.Finset.Sum

/-! The two old graphs bound the induced edge count of a replacement.
On an odd shore, give the puncture to the side of even cardinality so
that both original odd-set inequalities apply. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V W E F : Type*} (R : Overfull.V64.Multigraph V E) (L : Overfull.V64.Multigraph W F)
variable [Fintype W] [Fintype E] [Fintype F] (v : V) (z : W)
variable (pairing : R.incidentEdges v ≃ L.incidentEdges z)
local notation "S" => R.replaceVertex L v z pairing

theorem mem_inducedEdges_iff_incident {e : E} {X : Finset V} :
    e ∈ R.inducedEdges X ↔ ∀ x, R.Incident x e → x ∈ X := by
  rw [mem_inducedEdges]
  constructor
  · rintro ⟨hl,hr⟩ x (h | h) <;> subst x <;> assumption
  · intro h
    exact ⟨h _ (Or.inl rfl),h _ (Or.inr rfl)⟩

theorem inducedEdgeCount_replaceVertex_le (A : Finset (ReplacementVertex v z))
    (Q : Finset V) (K : Finset W)
    (left : ∀ x : {u : V // u ≠ v}, Sum.inl x ∈ A → x.val ∈ Q)
    (right : ∀ y : {u : W // u ≠ z}, Sum.inr y ∈ A → y.val ∈ K)
    (puncture : v ∈ Q ∨ z ∈ K) :
    (S).inducedEdgeCount A ≤ R.inducedEdgeCount Q + L.inducedEdgeCount K := by
  let g := R.insertedLabel L v z pairing
  let old := (R.inducedEdges Q).image (Sum.inl : E → E ⊕ L.inducedEdges (univ.erase z))
  let block := (L.inducedEdges K).image g
  have Rmem {e : E} (he : Sum.inl e ∈ (S).inducedEdges A)
      (root : R.Incident v e → v ∈ Q) : Sum.inl e ∈ old := by
    refine mem_image.mpr ⟨e,R.mem_inducedEdges_iff_incident.mpr ?_,rfl⟩
    intro x inc
    by_cases xv : x = v
    · subst x
      exact root inc
    · exact left ⟨x,xv⟩ (((S).mem_inducedEdges_iff_incident.mp he) _
        ((R.left_incident_old_iff L v z pairing _ _).mpr inc))
  have Lmem {f : F} (he : g f ∈ (S).inducedEdges A)
      (root : L.Incident z f → z ∈ K) : g f ∈ block := by
    refine mem_image.mpr ⟨f,L.mem_inducedEdges_iff_incident.mpr ?_,rfl⟩
    intro y inc
    by_cases yz : y = z
    · subst y
      exact root inc
    · exact right ⟨y,yz⟩ (((S).mem_inducedEdges_iff_incident.mp he) _
        ((R.right_incident_inserted_iff L v z pairing _ _).mpr inc))
  have sub : (S).inducedEdges A ⊆ old ∪ block := by
    rintro (e | f) he
    · by_cases inside : R.Incident v e
      · rcases puncture with yes | yes
        · exact mem_union_left _ (Rmem he fun _ => yes)
        · let i : R.incidentEdges v := ⟨e,R.mem_incidentEdges.mpr inside⟩
          have atz := L.mem_incidentEdges.mp (pairing i).property
          have paired : g (pairing i).val = .inl e := by
            simp only [g,insertedLabel,dite_eq_left atz]
            exact congrArg Sum.inl (congrArg Subtype.val (pairing.symm_apply_apply i))
          rw [← paired] at he ⊢
          exact mem_union_right _ (Lmem he fun _ => yes)
      · exact mem_union_left _ (Rmem he fun h => (inside h).elim)
    · have outside : ¬ L.Incident z f.val := by
        have ends := L.mem_inducedEdges.mp f.property
        rintro (eq | eq)
        · exact (mem_erase.mp ends.1).1 eq.symm
        · exact (mem_erase.mp ends.2).1 eq.symm
      have paired : g f.val = .inr f := by simp [g,insertedLabel,outside]
      rw [← paired] at he ⊢
      exact mem_union_right _ (Lmem he fun h => (outside h).elim)
  exact (card_le_card sub).trans ((card_union_le old block).trans
    (Nat.add_le_add card_image_le card_image_le))

theorem feasible_replaceVertex {d : ℕ} (hR : R.Feasible d) (hL : L.Feasible d) :
    (S).Feasible d := by
  constructor
  · rintro (x | y)
    · exact (R.degree_replaceVertex_left L v z pairing x).le.trans (hR.1 _)
    · exact (R.degree_replaceVertex_right L v z pairing y).le.trans (hL.1 _)
  intro A odd
  let U := A.toLeft.image Subtype.val
  let T := A.toRight.image Subtype.val
  have size : U.card + T.card = A.card := by
    simpa only [U,T,card_image_of_injective _ Subtype.val_injective] using
      (card_toLeft_add_card_toRight (u := A))
  have awayU : v ∉ U := by
    rintro h
    obtain ⟨x,_,eq⟩ := mem_image.mp h
    exact x.property eq
  have awayT : z ∉ T := by
    rintro h
    obtain ⟨y,_,eq⟩ := mem_image.mp h
    exact y.property eq
  have left (x : {u : V // u ≠ v}) (hx : Sum.inl x ∈ A) : x.val ∈ U :=
    mem_image.mpr ⟨x,mem_toLeft.mpr hx,rfl⟩
  have right (y : {w : W // w ≠ z}) (hy : Sum.inr y ∈ A) : y.val ∈ T :=
    mem_image.mpr ⟨y,mem_toRight.mpr hy,rfl⟩
  have combine (Q : Finset V) (K : Finset W)
      (bound : (S).inducedEdgeCount A ≤ R.inducedEdgeCount Q + L.inducedEdgeCount K)
      (oq : Odd Q.card) (ok : Odd K.card) (total : Q.card - 1 + (K.card - 1) = A.card - 1) :
      2 * (S).inducedEdgeCount A ≤ d * (A.card - 1) := by
    calc
      _ ≤ 2 * (R.inducedEdgeCount Q + L.inducedEdgeCount K) := Nat.mul_le_mul_left _ bound
      _ ≤ d * (Q.card - 1) + d * (K.card - 1) := by
        rw [Nat.mul_add]
        exact Nat.add_le_add (hR.2 Q oq) (hL.2 K ok)
      _ = _ := by rw [← Nat.mul_add,total]
  have oa := Nat.odd_iff.mp odd
  by_cases ot : Odd T.card
  · have t := Nat.odd_iff.mp ot
    have q : (insert v U).card = U.card + 1 := card_insert_of_notMem awayU
    apply combine (insert v U) T (R.inducedEdgeCount_replaceVertex_le L v z pairing A _ _
      (fun x hx => mem_insert_of_mem (left x hx)) right (Or.inl (mem_insert_self ..))) _ ot
    · omega
    · apply Nat.odd_iff.mpr
      omega
  · have t := Nat.not_odd_iff_even.mp ot
    have q : (insert z T).card = T.card + 1 := card_insert_of_notMem awayT
    apply combine U (insert z T) (R.inducedEdgeCount_replaceVertex_le L v z pairing A _ _
      left (fun y hy => mem_insert_of_mem (right y hy)) (Or.inr (mem_insert_self ..)))
    · apply Nat.odd_iff.mpr
      obtain ⟨k,hk⟩ := t
      omega
    · apply Nat.odd_iff.mpr
      obtain ⟨k,hk⟩ := t
      omega
    · obtain ⟨k,hk⟩ := t
      omega

end Overfull.V64.Multigraph
