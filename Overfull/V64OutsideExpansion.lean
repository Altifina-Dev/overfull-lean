import Overfull.V64OutsideExpansionStage
import Overfull.V64OutsideExpansionRestrict
import Overfull.V64InteriorColoring

/-! Lemma 11.4. The labels of the four expanded Petersen vertices and
of the deleted vertex are prescribed on both sides of the equivalence. -/

namespace Overfull.V64.OutsideAttachments

open Finset PetersenWeights Multigraph SharpExpansion
open scoped Classical

/-- A contraction on precisely the named four blocks. Each other surviving
label is a singleton, z has empty fiber, and all inter-fiber copies are counted. -/
def NamedExpansion (D r q : ℕ) (z : PetersenVertex) (B : Finset PetersenVertex) : Prop :=
  ∃ (T : FiniteGraph) (F : Type) (_ : Fintype F) (R : Multigraph PetersenVertex F) (π : T.Vertex → PetersenVertex),
    T.graph.order = 4*q+1 ∧ T.graph.Feasible D ∧ T.graph.MultiplicityLE r ∧ ¬ T.graph.Colorable D ∧
    PetersenObstruction R D ∧ vertexFiber π z = ∅ ∧
    (∀ a ∈ B, 3 ≤ (vertexFiber π a).card ∧ T.graph.Tight D (vertexFiber π a)) ∧
    (∀ a ∉ insert z B, ∃ v, vertexFiber π a = {v}) ∧
    ∀ a b, a ≠ b → a ≠ z → b ≠ z →
      (T.graph.edgesBetween (vertexFiber π a) (vertexFiber π b)).card = R.multiplicity a b

theorem expansion_positions {D r : ℕ} (hr : 0 < r) (large : 6*r-3 < D)
    (z : PetersenVertex) (B : Finset PetersenVertex) (four : B.card = 4) (away : z ∉ B) :
    NamedExpansion D r (evenOrder D r hr) z B ↔ CrossingPerfectMatching (insert z B)ᶜ := by
  classical
  let S := (insert z B)ᶜ
  have five : S.card = 5 := by rw [card_compl,card_insert_of_notMem away,four]; decide
  constructor
  · rintro ⟨T,F,instF,R,π,_,_,cap,_,obs,_,_,single,pairs⟩
    apply crossing_of_singleton_cap five hr large obs
    intro a ha b hb
    by_cases ne : a = b
    · subst b
      rw [R.multiplicity_self]
      omega
    obtain ⟨u,hu⟩ := single a (mem_compl.mp ha)
    obtain ⟨v,hv⟩ := single b (mem_compl.mp hb)
    have az : a ≠ z := fun eq => (mem_compl.mp ha) (eq ▸ mem_insert_self z B)
    have bz : b ≠ z := fun eq => (mem_compl.mp hb) (eq ▸ mem_insert_self z B)
    have eq := pairs a b ne az bz
    rw [hu,hv,T.graph.edgesBetween_singletons] at eq
    exact eq ▸ cap u v
  · intro matching
    let q := evenOrder D r hr
    let k := (q-2)/2
    have qmin : 2 ≤ q := evenOrder_two_le D hr
    obtain ⟨a,even⟩ := evenOrder_even D hr
    have size : q = 2*k+2 := by change q = a+a at even; dsimp [k]; omega
    have capacity : D ≤ r*(2*k+1) := by
      have h := evenOrder_capacity D hr
      change D ≤ r*(q-1) at h
      simpa only [show q-1 = 2*k+1 by omega] using h
    have hd : 3 ≤ D := by omega
    have nontrivial : 3 ≤ q-1 := by
      by_contra! h
      have u : q-1 ≤ 2 := by omega
      have v := Nat.mul_le_mul_left r u
      have v' : D ≤ r*(q-1) := evenOrder_capacity D hr
      omega
    obtain ⟨c,_,obs,cap⟩ := crossing_petersen hd matching
    let R := SharpPetersen.graph c
    have all (K : Finset PetersenVertex) : Nonempty (ExpansionStage R D r q S K) := by
      induction K using Finset.induction_on with
      | empty => exact expansion_start hr obs cap
      | insert x K fresh ih => exact ih.some.insert fresh hr hd size capacity
    let stage := (all B).some
    obtain ⟨x,one⟩ := stage.single z away
    have marked : stage.project x = z := mem_vertexFiber.mp (one ▸ mem_singleton_self x)
    have unique {u} (hit : stage.project u = z) : u = x := mem_singleton.mp (one ▸ mem_vertexFiber.mpr hit)
    let G := stage.T.graph
    let U : Finset stage.T.Vertex := univ.erase x
    let H : FiniteGraph := ⟨U,G.inducedEdges U,G.inducedOn U⟩
    let π (u : U) := stage.project u.val
    have ord : G.order = 10 + 4*(q-2) := four ▸ stage.order_eq
    have n : H.graph.order = 4*q+1 := by
      change Fintype.card U = _
      rw [Fintype.card_coe,card_erase_of_mem (mem_univ x),card_univ]
      change Fintype.card stage.T.Vertex = _ at ord
      omega
    have nonz (v : U) : stage.project v.val ≠ z := fun h => (mem_erase.mp v.property).1 (unique h)
    have allowed (u : U) : stage.project u.val ∈ B ∪ S := by
      by_cases h : stage.project u.val ∈ B
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_compl.mpr (by simpa [nonz u] using h))
    have capH : H.graph.MultiplicityLE r := by
      intro u v
      exact (G.multiplicity_inducedOn U u v).le.trans (stage.cap u.val v.val (allowed u) (allowed v))
    have regularEven : Even G.order := ⟨5+2*(q-2),by rw [ord]; omega⟩
    have bad : ¬ H.graph.Colorable D := fun h => stage.lower (G.colorable_of_vertexDeletion x stage.reg regularEven h)
    have fibers (w : PetersenVertex) (ne : w ≠ z) : originalVertices U (vertexFiber π w) = vertexFiber stage.project w :=
      fiber_delete_away stage.project x (fun eq => ne (eq.symm.trans marked))
    refine ⟨H,_,inferInstance,R,π,n,G.feasible_inducedOn stage.feasible U,capH,bad,obs,?_,?_,?_,?_⟩
    · exact eq_empty_iff_forall_notMem.mpr fun u hu => nonz u ((mem_vertexFiber (π := π)).mp hu)
    · intro w hw
      have ne : w ≠ z := fun eq => away (eq ▸ hw)
      have big := stage.big w hw
      have card := congrArg card (fibers w ne)
      rw [originalVertices_card,big.1] at card
      refine ⟨card ▸ nontrivial,G.tight_inducedOn _ ?_⟩
      rw [fibers w ne]
      exact big.2
    · intro w h
      have ne : w ≠ z := fun eq => h (eq ▸ mem_insert_self z B)
      obtain ⟨v,hv⟩ := stage.single w (fun inB => h (mem_insert_of_mem inB))
      apply card_eq_one.mp
      rw [← originalVertices_card U _,fibers w ne,hv,card_singleton]
    · intro a b ne az bz
      change ((G.inducedOn U).edgesBetween _ _).card = _
      rw [G.edgesBetween_inducedOn_original,fibers a az,fibers b bz]
      exact stage.counted a b ne

end Overfull.V64.OutsideAttachments
