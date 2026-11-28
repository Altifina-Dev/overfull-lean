import Overfull.FiveSaturation

/-! The exceptional pentagons in the original forbidden system. Physical
parts may split either normalized incidence pair. At least one pair at
every label remains in a single original part. -/

namespace Overfull.FiveActual

open Finset ContractCircuit FiveCorners
open RepairFive (Edge tail head red touches)
open private mem_bank from Overfull.FiveActual

/-- A presentation of the exceptional system in the manuscript's
pentagon coordinates, retaining the original edge and part identities. -/
structure Exceptional {P E : Type*} (A : System L P E) (es : Finset E) where
  order : L ≃ L
  single : ∀ v u : L, v≠u → ((actual A es).bank v u).card=1
  colorOfPart : L → P → Bool
  refines : ∀ (v : L) (i : Edge) (f : E),
    f∈(actual A es).bank (order (tail i)) (order (head i)) → touches v i=true →
    colorOfPart v (partAt A (order v) f) = red i
  paired : ∀ v : L, ∃ (b : Bool) (p : P), ∀ (i : Edge) (f : E),
    f∈(actual A es).bank (order (tail i)) (order (head i)) → touches v i=true → red i=b →
    partAt A (order v) f = p

private theorem merge_some {P : Type*} (choice : L → Option P) (v : L) (p q : P)
    (h : FourLabel.mergeParts choice v p = some q) : p=q := by
  classical
  cases eq : choice v with
  | none => simpa [FourLabel.mergeParts,eq] using h
  | some picked =>
    by_cases a : p=picked
    · simpa [FourLabel.mergeParts,eq,a] using h
    · simp [FourLabel.mergeParts,eq,a] at h

/-- No admissibility-preserving circuit removal is possible only if the
original complete-support five-label system is exceptional. Multiplicities
and original forbidden-part sizes are unrestricted. -/
theorem complete_exceptional {P E : Type} (A : System L P E) (es : Finset E)
    (loopless : ∀ f∈es, (A.left f).1≠(A.right f).1)
    (complete : ∀ v u : L, v≠u → ∃ f∈es, joins A f v u)
    (adm : Admissible A es.val) (even : EvenCuts A es.val) (irr : ¬Reducible A es) :
    Nonempty (Exceptional A es) := by
  classical
  let H := FourLabel.normalized A es.val
  let m := FourLabel.mergeParts (FourLabel.halfChoice A es.val)
  obtain ⟨C⟩ := chart_exists A es loopless complete adm even irr
  have commutes (v : L) (f : E) (hit : incident A v f) :
      partAt H v f = m v (partAt A v f) := by
    by_cases hl : (A.left f).1=v
    · simp [partAt,H,m,FourLabel.normalized,FourLabel.changeParts,FourLabel.partMap,hl]
    · have hr := hit.resolve_left hl
      simp [partAt,H,m,FourLabel.normalized,FourLabel.changeParts,FourLabel.partMap,hl,hr]
  have same (v : L) (i : Edge) (f : E)
      (inClass : f∈(actual A es).bank (C.perm (tail i)) (C.perm (head i))) (neighbor : touches v i=true) :
      m (C.perm v) (partAt A (C.perm v) f)=C.port v (red i) := by
    have joined := ((mem_bank _ _ _ _ _).mp inClass).2.2
    have j : tail i=v ∨ head i=v := by simpa [touches] using neighbor
    rw [←normalized_bank A es] at inClass
    change f∈C.bank i at inClass
    rcases j with rfl | rfl
    · have nhit : incident A (C.perm (tail i)) f := joined.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
      exact (commutes _ f nhit).symm.trans ((C.physical i).1 f inClass)
    · have nhit : incident A (C.perm (head i)) f := joined.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
      exact (commutes _ f nhit).symm.trans
        ((C.physical i).2 f ((actual H es).symm _ _ ▸ inClass))
  let colorOfPart (v : L) (p : P) := decide (m (C.perm v) p = C.port v true)
  refine ⟨⟨C.perm,native_multiplicity_one A es loopless complete adm even irr,colorOfPart,?_,?_⟩⟩
  · intro v i f inf touch
    have agree := same v i f inf touch
    cases col : red i <;> simp [colorOfPart,agree,col,Ne.symm (C.separate v)]
  · intro v
    have present : ∃ (b : Bool) (p : P), C.port v b=some p := by
      cases hp : C.port v true with
      | some p => exact ⟨true,p,hp⟩
      | none =>
        cases hq : C.port v false with
        | some q => exact ⟨false,q,hq⟩
        | none => exact ((C.separate v) (hp.trans hq.symm)).elim
    obtain ⟨b,p,eq⟩ := present
    refine ⟨b,p,?_⟩
    intro i f inf touch col
    have agree := same v i f inf touch
    rw [col,eq] at agree
    exact merge_some _ _ _ p agree

end Overfull.FiveActual
