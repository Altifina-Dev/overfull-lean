import Overfull.V69SharpFiveDeletion
import Overfull.V64ContractionGluing

/-! Contracting four of the five outer cliques. The vertices of the fifth
clique remain individually labeled. The other eight Petersen positions
each become one vertex. -/

namespace Overfull.V69.Sharp

open Finset Overfull.V64 Overfull.V64.Multigraph
open scoped Classical

variable {D : ℕ} (s : FiveStage D) (i : Fin 5)

abbrev OtherPositions (i : Fin 5) := {w : PetersenVertex // w ≠ zeroTip ∧ w ≠ (false,i)}
abbrev PartialVertex := (outerBlock s i) ⊕ OtherPositions i

theorem live_project_ne (v : alive s) : s.project v.val ≠ zeroTip := by
  intro eq
  have inside := mem_vertexFiber.mpr eq
  rw [tip_fiber,mem_singleton] at inside
  exact (mem_erase.mp v.property).1 inside

noncomputable def collapse (v : alive s) : PartialVertex s i :=
  if h : s.project v.val = (false,i) then .inl ⟨v,mem_vertexFiber.mpr h⟩
  else .inr ⟨s.project v.val,live_project_ne s v,h⟩

noncomputable abbrev partialGraph := (punctured s).contract (collapse s i)

def position : PartialVertex s i → PetersenVertex
  | .inl _ => (false,i)
  | .inr w => w.val

theorem position_collapse (v : alive s) : position s i (collapse s i v) = s.project v.val := by
  unfold collapse
  split <;> simp_all [position]

theorem live_onto (large : 5 ≤ D) {w : PetersenVertex} (ne : w ≠ zeroTip) :
    ∃ v : alive s, s.project v.val = w := by
  have card : 0 < (vertexFiber s.project w).card := by
    rcases stage_blocks s w with one | big <;> omega
  obtain ⟨v,hv⟩ := card_pos.mp card
  have hit := mem_vertexFiber.mp hv
  refine ⟨⟨v,mem_erase.mpr ⟨?_,mem_univ _⟩⟩,hit⟩
  exact fun eq => ne (hit.symm.trans (eq ▸ tip_project s))

theorem collapse_onto (large : 5 ≤ D) : Function.Surjective (collapse s i) := by
  rintro (v|w)
  · exact ⟨v.val,by simp [collapse,mem_vertexFiber.mp v.property]⟩
  · obtain ⟨v,hv⟩ := live_onto s large w.property.1
    exact ⟨v,by simp [collapse,hv,w.property.2]⟩

theorem partial_order : (partialGraph s i).order = D+8 := by
  have eight : Fintype.card (OtherPositions i) = 8 := by revert i; decide
  change Fintype.card (_ ⊕ _) = _
  rw [Fintype.card_sum,Fintype.card_coe,(outer_full s i).1,eight]

theorem collapse_fiber_left (v : outerBlock s i) : vertexFiber (collapse s i) (.inl v) = {v.val} := by
  ext u
  rw [mem_vertexFiber,mem_singleton]
  constructor
  · intro eq
    unfold collapse at eq
    split at eq
    · exact congrArg Subtype.val (Sum.inl.inj eq)
    · contradiction
  · rintro rfl
    simp [collapse,mem_vertexFiber.mp v.property]

theorem collapse_fiber_right (w : OtherPositions i) : vertexFiber (collapse s i) (.inr w) =
    vertexFiber (fun v : alive s => s.project v.val) w.val := by
  ext u
  rw [mem_vertexFiber,mem_vertexFiber]
  constructor
  · exact fun eq => (position_collapse s i u).symm.trans (congrArg (position s i) eq)
  · intro hit
    simp [collapse,hit,w.property.2]

theorem live_single {w : PetersenVertex} (hw : w ∉ fivePositions) (ne : w ≠ zeroTip) :
    ∃ v, vertexFiber (fun u : alive s => s.project u.val) w = {v} := by
  obtain ⟨v,hv⟩ := s.single w hw
  apply card_eq_one.mp
  rw [← originalVertices_card (alive s) _,fiber_delete_away s.project _ (by rw [tip_project]; exact ne.symm),hv,card_singleton]

theorem collapse_tight (v : PartialVertex s i) : (punctured s).Tight D (vertexFiber (collapse s i) v) := by
  rcases v with v|w
  · rw [collapse_fiber_left]
    exact (punctured s).tight_singleton _ _
  · rw [collapse_fiber_right]
    obtain ⟨⟨b,j⟩,hz,hj⟩ := w
    cases b
    · exact (outer_full s j).2
    · obtain ⟨v,hv⟩ := live_single s (by simp [fivePositions]) hz
      rw [hv]
      exact (punctured s).tight_singleton _ _

theorem collapse_identifies (u v : alive s) : collapse s i u = collapse s i v ↔
    u = v ∨ ∃ j, j ≠ i ∧ u ∈ outerBlock s j ∧ v ∈ outerBlock s j := by
  constructor
  · intro eq
    have same := (position_collapse s i u).symm.trans ((congrArg (position s i) eq).trans (position_collapse s i v))
    by_cases atI : s.project u.val = (false,i)
    · have also := same.symm.trans atI
      simp only [collapse,dite_eq_left atI,dite_eq_left also,Sum.inl.injEq,Subtype.mk.injEq] at eq
      exact .inl eq
    · rcases hw : s.project u.val with ⟨b,j⟩
      cases b
      · exact .inr ⟨j,fun h => atI (h ▸ hw),mem_vertexFiber.mpr hw,mem_vertexFiber.mpr (same.symm.trans hw)⟩
      · obtain ⟨x,hx⟩ := live_single s (by simp [fivePositions]) (fun h => live_project_ne s u (hw.trans h))
        have bound := card_le_one.mp (show (vertexFiber (fun a : alive s => s.project a.val) (true,j)).card ≤ 1 by rw [hx,card_singleton])
        exact .inl (bound u (mem_vertexFiber.mpr hw) v (mem_vertexFiber.mpr (same.symm.trans hw)))
  · rintro (rfl|⟨j,ne,hu,hv⟩)
    · rfl
    · have uhit := mem_vertexFiber.mp hu
      have vhit := mem_vertexFiber.mp hv
      have neq : (false,j) ≠ (false,i) := fun h => ne (congrArg Prod.snd h)
      simp [collapse,uhit,vhit,neq]

end Overfull.V69.Sharp
