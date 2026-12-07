import Overfull.V69SharpSixCliques
import Overfull.V64OutsideExpansionRestrict
import Overfull.V64SharpEraseTight

/-! The five expanded outer Petersen vertices after deletion of the
singleton inner vertex of index zero. -/

namespace Overfull.V69.Sharp

open Finset Overfull.V64 Overfull.V64.Multigraph SharpExpansion
open scoped Classical

def fivePositions : Finset PetersenVertex := univ.filter (fun v => v.1 = false)

abbrev FiveStage (D : ℕ) := Stage D fivePositions

theorem outer_in_five (i : Fin 5) : (false,i) ∈ fivePositions := by simp [fivePositions]

theorem five_stage {D : ℕ} (large : 5 ≤ D) (odd : Odd D) : Nonempty (FiveStage D) :=
  spoke_stage large odd _ outer_in_five

def zeroTip : PetersenVertex := (true,0)

variable {D : ℕ} (s : FiveStage D)

private theorem zeroTip_out : zeroTip ∉ fivePositions := by decide

noncomputable def deletedTip := (s.single zeroTip zeroTip_out).choose

theorem tip_fiber : vertexFiber s.project zeroTip = {deletedTip s} :=
  (s.single zeroTip zeroTip_out).choose_spec

theorem tip_project : s.project (deletedTip s) = zeroTip :=
  mem_vertexFiber.mp (tip_fiber s ▸ mem_singleton_self _)

noncomputable abbrev alive := (univ : Finset s.T.Vertex).erase (deletedTip s)
noncomputable abbrev punctured := s.T.graph.inducedOn (alive s)
noncomputable abbrev outerBlock (i : Fin 5) :=
  vertexFiber (fun u : alive s => s.project u.val) (false,i)

theorem five_order : s.T.graph.order = 5*D+5 := by
  have n := s.order_eq
  have five : fivePositions.card = 5 := by decide
  rw [five] at n
  by_cases zero : D=0
  · subst D
    have big := (s.big (false,0) (outer_in_five 0)).2.1.pos
    have sz := (s.big (false,0) (outer_in_five 0)).1
    omega
  · omega

theorem five_even (odd : Odd D) : Even s.T.graph.order := by
  obtain ⟨k,eq⟩ := odd
  exact ⟨5*k+5,by rw [five_order]; omega⟩

theorem alive_order : (punctured s).order = 5*D+4 := by
  have n := five_order s
  change Fintype.card s.T.Vertex = _ at n
  simp [order,alive,n]

theorem outer_original (i : Fin 5) :
    originalVertices (alive s) (outerBlock s i) = vertexFiber s.project (false,i) :=
  fiber_delete_away s.project _ (by rw [tip_project]; decide +revert)

theorem outer_full (i : Fin 5) : (outerBlock s i).card = D ∧ (punctured s).Tight D (outerBlock s i) := by
  have b := s.big (false,i) (outer_in_five i)
  rw [← outer_original s i] at b
  refine ⟨?_,s.T.graph.tight_inducedOn _ b.2⟩
  simpa only [originalVertices_card,Nat.add_sub_cancel] using b.1

theorem lifted_tight (X : Finset (alive s)) (tight : (punctured s).Tight D X) :
    s.T.graph.Tight D (originalVertices (alive s) X) := by
  refine ⟨by rw [originalVertices_card]; exact tight.1,?_⟩
  rw [originalVertices_card,← s.T.graph.inducedEdgeCount_inducedOn]
  exact tight.2

theorem equal_univ_of_co_single {X : Finset (alive s)}
    (one : (originalVertices (alive s) X)ᶜ.card = 1) : X = univ := by
  rw [card_compl,originalVertices_card] at one
  apply eq_univ_of_card
  have le := X.card_le_univ
  simp only [Fintype.card_coe,alive,card_erase_of_mem,mem_univ,card_univ] at le ⊢
  omega

theorem punctured_cases (large : 5 ≤ D) (X : Finset (alive s)) (tight : (punctured s).Tight D X) :
    X.card = 1 ∨ X = univ ∨ ∃ i, X = outerBlock s i := by
  let A := originalVertices (alive s) X
  have tip : deletedTip s ∉ A := by
    intro hz
    exact (mem_erase.mp (originalVertices_subset _ _ hz)).1 rfl
  rcases stage_tight_cases s large A (lifted_tight s X tight) with single | co | ⟨w,whole|whole⟩
  · exact .inl ((originalVertices_card _ _).symm.trans single)
  · exact .inr (.inl (equal_univ_of_co_single s co))
  · by_cases hw : w ∈ fivePositions
    · obtain ⟨b,i⟩ := w
      have hb : b = false := (mem_filter.mp hw).2
      subst b
      refine .inr (.inr ⟨i,?_⟩)
      ext v
      rw [← mem_originalVertices (U := alive s) (u := v),
        show originalVertices (alive s) X = _ from whole,mem_vertexFiber,mem_vertexFiber]
    · obtain ⟨v,hv⟩ := s.single w hw
      have one : A.card = 1 := by rw [whole,hv,card_singleton]
      exact .inl ((originalVertices_card _ _).symm.trans one)
  · have hit := mem_compl.mpr tip
    rw [whole,mem_vertexFiber,tip_project] at hit
    subst w
    apply Or.inr (Or.inl (equal_univ_of_co_single s ?_))
    rw [whole,tip_fiber,card_singleton]

end Overfull.V69.Sharp
