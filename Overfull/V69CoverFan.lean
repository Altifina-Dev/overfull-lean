import Overfull.V69CoverKempe
import Overfull.V64CoreBounds

/-! Rotating a two-edge fan at the missing edge of a coloring, as in
the proof of Lemma 13.4. -/

namespace Overfull.V69.Cover

open Finset Overfull.V64 Overfull.V64.Kempe
open scoped Classical

variable {V E C : Type*} {G : Multigraph V E}

private theorem recolor (f : Coloring G C) (q : E) (b : C)
    (free : ∀ y, G.Incident y q → ¬hit f y b) :
    ∃ g : Coloring G C, ∀ e, g e = if e = q then b else f e := by
  let c (e : E) := if e = q then b else f e
  have proper : G.Proper c := by
    intro y e k he hk eq
    by_cases h : e = q <;> by_cases j : k = q
    · exact h.trans j.symm
    · subst e
      exact (free y he ⟨k,hk,by simpa [c,j] using eq.symm⟩).elim
    · subst k
      exact (free y hk ⟨e,he,by simpa [c,h] using eq⟩).elim
    · exact f.proper he hk (by simpa [c,h,j] using eq)
  exact ⟨⟨c,proper⟩,fun _ => rfl⟩

variable [Fintype E] {D : ℕ} (e : E)
local notation "J" => G.onEdges (univ.erase e)

private theorem fill (f : Coloring J (Fin D)) (a : Fin D)
    (free : ∀ y, G.Incident y e → ¬hit f y a) : G.Colorable D := by
  let c (k : E) := if h : k ∈ univ.erase e then f ⟨k,h⟩ else a
  refine ⟨c,?_⟩
  intro y i j hi hj eq
  by_cases im : i ∈ (univ : Finset E).erase e <;> by_cases jm : j ∈ (univ : Finset E).erase e
  · exact congrArg Subtype.val (@f.proper y ⟨i,im⟩ ⟨j,jm⟩ hi hj (by
      simpa only [c,dite_eq_left im,dite_eq_left jm] using eq))
  · have je : j = e := by simpa using jm
    exact (free y (je ▸ hj) ⟨⟨i,im⟩,hi,by simpa only [c,dite_eq_left im,dite_eq_right jm] using eq⟩).elim
  · have ie : i = e := by simpa using im
    exact (free y (ie ▸ hi) ⟨⟨j,jm⟩,hj,by simpa only [c,dite_eq_right im,dite_eq_left jm] using eq.symm⟩).elim
  · simp only [mem_erase,mem_univ,and_true,not_not] at im jm
    exact im.trans jm.symm

omit [Fintype E] in
private theorem endpoints_free {x v : V} (hx : G.Incident x e) (hv : G.Incident v e) (ne : x ≠ v)
    (p : V → Prop) (px : p x) (pv : p v) : ∀ y, G.Incident y e → p y := by
  intro y hy
  rcases G.eq_or_eq_otherEnd hx hy with rfl | other
  · exact px
  · rwa [other,G.otherEnd_eq hx hv ne.symm]

theorem fill_from_ends {x v : V} (hx : G.Incident x e) (hv : G.Incident v e) (ne : x ≠ v)
    (f : Coloring J (Fin D)) {a : Fin D} (fx : ¬hit f x a) (fv : ¬hit f v a) : G.Colorable D :=
  fill e f a (endpoints_free e hx hv ne _ fx fv)

theorem rotate_and_fill {x v : V} (hx : G.Incident x e) (hv : G.Incident v e) (ne : x ≠ v)
    (f : Coloring J (Fin D)) (q : ↥((univ : Finset E).erase e)) (xq : (J).Incident x q) {a b : Fin D}
    (color : f q = a) (fv : ¬hit f v a) (fx : ¬hit f x b) (fw : ¬hit f ((J).otherEnd x q) b) :
    G.Colorable D := by
  have ab : a ≠ b := fun eq => fx ⟨q,xq,color.trans eq⟩
  have both : ∀ y, (J).Incident y q → ¬hit f y b := by
    intro y hy
    rcases (J).eq_or_eq_otherEnd xq hy with rfl | rfl
    · exact fx
    · exact fw
  obtain ⟨g,vals⟩ := recolor f q b both
  apply fill_from_ends e hx hv ne g (a := a)
  · rintro ⟨k,hk,eq⟩
    rw [vals] at eq
    split at eq
    · exact ab eq.symm
    · next diff => exact diff (edge_unique f hk xq (eq.trans color.symm))
  · rintro ⟨k,hk,eq⟩
    rw [vals] at eq
    split at eq
    · exact ab eq.symm
    · exact fv ⟨k,hk,eq⟩

/-- Every color missing at the leaf v occurs at the opposite end of the
edge of color a at x. This is the degree constraint's Kempe step. -/
theorem fan_missing_hits [Fintype V] {x v : V} (hx : G.Incident x e) (hv : G.Incident v e)
    (ne : x ≠ v) (bad : ¬G.Colorable D) (f : Coloring J (Fin D))
    (q : ↥((univ : Finset E).erase e)) (xq : (J).Incident x q) {a b : Fin D} (color : f q = a)
    (fv : ¬hit f v a) (fx : ¬hit f x b) :
    ∀ c, ¬hit f v c → hit f ((J).otherEnd x q) c := by
  intro c missing
  let w := (J).otherEnd x q
  have wq : (J).Incident w q := (J).otherEnd_incident x q
  have xw : x ≠ w := ((J).otherEnd_ne xq).symm
  have vw : v ≠ w := fun eq => fv ⟨q,eq ▸ wq,color⟩
  by_contra absent
  obtain ⟨g,gx,leaf,other⟩ := switch_leaf f b c ne xw vw fx missing absent
  rcases leaf with gv | gw
  · exact bad (fill_from_ends e hx hv ne g gx gv)
  · have ab : a ≠ b := fun eq => fx ⟨q,xq,color.trans eq⟩
    have ac : a ≠ c := fun eq => absent ⟨q,wq,color.trans eq⟩
    have aval := other a ab ac
    have gva : ¬hit g v a := by
      rintro ⟨k,hk,col⟩
      exact fv ⟨k,hk,(aval k).mp col⟩
    exact bad (rotate_and_fill e hx hv ne g q xq ((aval q).mpr color) gva gx gw)

end Overfull.V69.Cover
