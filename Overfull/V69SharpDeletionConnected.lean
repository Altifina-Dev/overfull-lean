import Overfull.V64CutCounts
import Overfull.V64SharpEraseTight
import Overfull.V64SharpDeletionCounts
import Overfull.V64ApplicationsCritical

/-! Deleting any one vertex from a connected even regular feasible graph
preserves connectedness. An odd component of the deletion exhausts the
cut capacity of the deleted vertex. -/

namespace Overfull.V69.Sharp

open Finset Overfull.V64 Overfull.V64.Multigraph
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E)

theorem deletion_connected {D : ℕ} (reg : G.Regular D) (feasible : G.Feasible D)
    (connected : G.Connected) (even : Even G.order) (z : V) :
    (G.vertexDeletion z).Connected := by
  classical
  let U := (univ : Finset V).erase z
  let J := G.inducedOn U
  have pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨z⟩
  have sz : U.card = Fintype.card V-1 := by simp [U]
  obtain ⟨k,hk⟩ := even
  change Fintype.card V = k+k at hk
  change J.Connected
  refine ⟨Fintype.card_pos_iff.mp (by rw [Fintype.card_coe]; omega),?_⟩
  intro X hx proper
  by_contra! no
  have avoid (Y : Finset U) : z ∉ originalVertices U Y := by
    intro hit
    exact (mem_erase.mp (originalVertices_subset U Y hit)).1 rfl
  have cut (Y : Finset U) (uncrossed : ∀ e, ¬ J.Crosses Y e) :
      G.boundaryEdges (originalVertices U Y) ⊆ G.incidentEdges z := by
    intro e he
    by_contra missing
    have miss : ¬ G.Incident z e := fun h => missing (G.mem_incidentEdges.mpr h)
    have inside : e ∈ G.inducedEdges U := by
      apply G.mem_inducedEdges.mpr
      simpa [U,Incident,eq_comm] using miss
    let f : G.inducedEdges U := ⟨e,inside⟩
    have crosses := (G.crosses_iff_ends _ e).mp (mem_filter.mp he).2
    apply uncrossed f ((J.crosses_iff_ends _ f).mpr ?_)
    rw [← mem_originalVertices (u := (J.ends f).1),← mem_originalVertices (u := (J.ends f).2)]
    exact crosses
  have noC (e) : ¬ J.Crosses Xᶜ e := by
    have h := no e
    change ¬ J.Crosses X e at h
    rw [J.crosses_iff_ends] at h ⊢
    simp only [mem_compl]
    tauto
  let A := originalVertices U X
  let B := originalVertices U Xᶜ
  have subA := cut X no
  have subB := cut Xᶜ noC
  have disAB : Disjoint A B := by
    apply disjoint_left.mpr
    intro v ha hb
    let u : U := ⟨v,originalVertices_subset U X ha⟩
    exact (mem_compl.mp ((mem_originalVertices (u := u)).mp hb))
      ((mem_originalVertices (u := u)).mp ha)
  have dis : Disjoint (G.boundaryEdges A) (G.boundaryEdges B) := by
    apply disjoint_left.mpr
    intro e ea eb
    have crossedA := (G.crosses_iff_ends A e).mp (mem_filter.mp ea).2
    have crossedB := (G.crosses_iff_ends B e).mp (mem_filter.mp eb).2
    have inc := G.mem_incidentEdges.mp (subA ea)
    have za : z ∉ A := avoid X
    have zb : z ∉ B := avoid Xᶜ
    have sep := disjoint_left.mp disAB
    rcases inc with h|h <;> rw [← h] at crossedA crossedB <;> grind
  have sum := card_le_card (union_subset subA subB)
  change ((G.boundaryEdges A) ∪ G.boundaryEdges B).card ≤ G.degree z at sum
  rw [card_union_of_disjoint dis,reg] at sum
  have positive (Y : Finset U) (hy : Y.Nonempty) :
      0 < (G.boundaryEdges (originalVertices U Y)).card := by
    obtain ⟨u,hu⟩ := hy
    obtain ⟨e,he⟩ := connected.2 (originalVertices U Y) ⟨u.val,mem_originalVertices.mpr hu⟩
      (fun full => avoid Y (full ▸ mem_univ z))
    exact card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have nonC : Xᶜ.Nonempty := by
    by_contra! empty
    exact proper (by simpa using congrArg (fun Y : Finset U => Yᶜ) empty)
  have pa := positive X hx
  have pb := positive Xᶜ nonC
  have ca : A.card = X.card := originalVertices_card _ _
  have cb : B.card = U.card-X.card := by rw [originalVertices_card,card_compl,Fintype.card_coe]
  have bound : X.card ≤ U.card := by simpa only [Fintype.card_coe] using X.card_le_univ
  have odd : Odd A.card ∨ Odd B.card := by
    simp only [Nat.odd_iff]
    omega
  rcases odd with o|o
  · have := G.odd_cut_of_regular_noOverfull reg feasible.2 o
    change 0 < (G.boundaryEdges B).card at pb
    omega
  · have := G.odd_cut_of_regular_noOverfull reg feasible.2 o
    change 0 < (G.boundaryEdges A).card at pa
    omega

end Overfull.V69.Sharp
