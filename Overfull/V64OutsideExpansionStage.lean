import Overfull.V64OutsideExpansionFibers
import Overfull.V64OutsideExpansionPositions
import Overfull.V64SharpRegularFamily
import Overfull.V64ReplacementFeasibility

/-! Expand any prescribed subset of Petersen labels. The actual projection
to the original Petersen labels is retained at each replacement. -/

namespace Overfull.V64.OutsideAttachments

open Finset Multigraph SharpExpansion
open scoped Classical

structure ExpansionStage {F : Type} [Fintype F] (R : Multigraph PetersenVertex F) (D r q : ℕ)
    (S K : Finset PetersenVertex) where
  T : FiniteGraph
  project : T.Vertex → PetersenVertex
  order_eq : T.graph.order = 10 + K.card*(q-2)
  reg : T.graph.Regular D
  feasible : T.graph.Feasible D
  lower : ¬ T.graph.Colorable D
  big : ∀ a ∈ K, (vertexFiber project a).card = q-1 ∧ T.graph.Tight D (vertexFiber project a)
  single : ∀ a ∉ K, ∃ v, vertexFiber project a = {v}
  counted : ∀ a b, a ≠ b → (T.graph.edgesBetween (vertexFiber project a) (vertexFiber project b)).card = R.multiplicity a b
  cap : ∀ u v, project u ∈ K ∪ S → project v ∈ K ∪ S → T.graph.multiplicity u v ≤ r

variable {F : Type} [Fintype F] {R : Multigraph PetersenVertex F} {D r q : ℕ} {S K : Finset PetersenVertex}

theorem expansion_start (hr : 0 < r) (obs : PetersenObstruction R D)
    (limit : ∀ a ∈ S, ∀ b ∈ S, R.multiplicity a b ≤ 1) : Nonempty (ExpansionStage R D r q S ∅) := by
  classical
  let T : FiniteGraph := ⟨PetersenVertex,F,R⟩
  have fiber (a : PetersenVertex) : vertexFiber id a = {a} := by ext v; simp
  have size : T.graph.order = 10 := by change Fintype.card PetersenVertex = 10; decide
  refine ⟨⟨T,id,by simpa using size,obs.2.1,obs.1,obs.not_colorable,by simp,fun a _ => ⟨a,fiber a⟩,?_,?_⟩⟩
  · intro a b _
    change (R.edgesBetween (vertexFiber id a) (vertexFiber id b)).card = _
    rw [fiber,fiber,R.edgesBetween_singletons]
    rfl
  · intro u v hu hv
    exact (limit _ (by simpa using hu) _ (by simpa using hv)).trans hr

set_option maxHeartbeats 600000 in
private theorem ExpansionStage.insertGadget (s : ExpansionStage R D r q S K) {a : PetersenVertex} (ha : a ∉ K)
    {W F' : Type} [Fintype W] [Fintype F'] (L : Multigraph W F') (z : W)
    (hd : 0 < D) (qmin : 2 ≤ q) (even : Even q) (qL : L.order = q)
    (regL : L.Regular D) (factor : L.OneFactorization D) (bound : L.MultiplicityLE r) :
    Nonempty (ExpansionStage R D r q S (insert a K)) := by
  classical
  obtain ⟨v,fiber⟩ := s.single a ha
  have old : s.project v = a := mem_vertexFiber.mp (fiber ▸ mem_singleton_self v)
  have unique {x : s.T.Vertex} (h : s.project x = a) : x = v := mem_singleton.mp (fiber ▸ mem_vertexFiber.mpr h)
  let G := s.T.graph
  let pairing : G.incidentEdges v ≃ L.incidentEdges z :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe]; exact (s.reg v).trans (regL z).symm)
  let T := s.T.replaced L v z pairing
  let ψ := s.project ∘ replacementProjection v z
  have inserted : vertexFiber ψ a = replacementBlock v z := by
    have singleOld : vertexFiber s.project (s.project v) = {v} := by rw [old,fiber]
    exact (congrArg (vertexFiber ψ) old.symm).trans (projection_fiber_inserted v z s.project singleOld)
  have lifted (w : PetersenVertex) (ne : w ≠ a) :
      vertexFiber ψ w = replacementLiftsSet v z (vertexFiber s.project w) :=
    projection_fiber_replacement v z s.project (fun eq => ne (eq.symm.trans old))
  have away (w : PetersenVertex) (ne : w ≠ a) : v ∉ vertexFiber s.project w :=
    fun h => ne ((mem_vertexFiber.mp h).symm.trans old)
  have feasL : L.Feasible D := ⟨fun x => (regL x).le,L.noOverfull_of_colorable ⟨factor.choose,factor.choose_spec.1⟩⟩
  refine ⟨⟨T,ψ,?_,G.regular_replaceVertex L v z pairing s.reg regL,
    G.feasible_replaceVertex L v z pairing s.feasible feasL,
    fun h => s.lower (G.colorable_of_replaceVertex L v z pairing (by omega) factor h),?_,?_,?_,?_⟩⟩
  · have total := G.order_replaceVertex L v z pairing
    change (G.replaceVertex L v z pairing).order = _
    rw [total,show G.order = _ from s.order_eq,qL,card_insert_of_notMem ha,Nat.add_mul,Nat.one_mul]
    omega
  · intro w hw
    change (vertexFiber ψ w).card = q-1 ∧ (G.replaceVertex L v z pairing).Tight D (vertexFiber ψ w)
    rcases mem_insert.mp hw with rfl | inK
    · rw [inserted,card_replacementBlock]
      exact ⟨congrArg (·-1) qL,tight_replacementBlock v z G L pairing regL (qL ▸ even)⟩
    · have ne : w ≠ a := fun eq => ha (eq ▸ inK)
      rw [lifted w ne,card_replacementLiftsSet _ _ _ (away w ne)]
      exact ⟨(s.big w inK).1,tight_replacementLiftsSet v z G L pairing (away w ne) (s.big w inK).2⟩
  · intro w hw
    obtain ⟨x,hx⟩ := s.single w (fun h => hw (mem_insert_of_mem h))
    have ne : w ≠ a := fun eq => hw (eq ▸ mem_insert_self a K)
    apply card_eq_one.mp
    change (vertexFiber ψ w).card = 1
    rw [lifted w ne,card_replacementLiftsSet _ _ _ (away w ne),hx,card_singleton]
  · intro x y ne
    exact (edgesBetween_projection_replaced G L v z pairing s.project ne).trans (s.counted x y ne)
  · intro x y hx hy
    have oldSafe (x : {u : s.T.Vertex // u ≠ v}) (h : ψ (.inl x) ∈ insert a K ∪ S) :
        s.project x.val ∈ K ∪ S := by
      change s.project x.val ∈ insert a K ∪ S at h
      have ne : s.project x.val ≠ a := fun eq => x.property (unique eq)
      simpa [insert_union,ne] using h
    rcases x with x | x <;> rcases y with y | y
    · exact (G.multiplicity_replaceVertex_left L v z pairing x y).le.trans (s.cap x.val y.val (oldSafe x hx) (oldSafe y hy))
    · exact (G.multiplicity_replaceVertex_cross L v z pairing x y).trans (bound _ _)
    · exact (swap_multiplicity T.graph _ _).le.trans ((G.multiplicity_replaceVertex_cross L v z pairing y x).trans (bound _ _))
    · exact (G.multiplicity_replaceVertex_right L v z pairing x y).le.trans (bound _ _)

theorem ExpansionStage.insert (s : ExpansionStage R D r q S K) {a : PetersenVertex} (ha : a ∉ K)
    (hr : 0 < r) (hd : 3 ≤ D) {k : ℕ} (size : q = 2*k+2) (capacity : D ≤ r*(2*k+1)) :
    Nonempty (ExpansionStage R D r q S (insert a K)) := by
  obtain ⟨P,_,regL,factor,bound,_,_⟩ := SharpRounds.gadget hr hd capacity
  exact s.insertGadget ha (SharpRounds.graph P) none (by omega) (by omega) ⟨k+1,by omega⟩
    ((SharpRounds.order P).trans size.symm) regL factor bound

end Overfull.V64.OutsideAttachments
