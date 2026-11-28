import Overfull.BoundaryApplication
import Overfull.Critical

/-! The cut at the fifth label of an embedded critical graph, as in §4.3. -/

namespace Overfull.BoundaryApplication

open Finset SimpleGraph
open scoped Classical

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} [DecidableRel G.Adj] {R : SimpleGraph W} [DecidableRel R.Adj]

private theorem on_cut (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) (u v : V) :
    s(u,v) ∈ graphCutEdges H S ↔ H.Adj u v ∧ ¬ (u ∈ S ↔ v ∈ S) := by
  simp only [graphCutEdges, mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.toFinset_mk_eq,
    insert_subset_iff, singleton_subset_iff, mem_compl]
  tauto

private theorem external_neighbors (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (y : V) (outside : y ∉ S) :
    ((graphCutEdges H S).filter fun e => y ∈ e).card =
      (S.filter fun u => H.Adj y u).card := by
  let f : V ↪ Sym2 V := ⟨fun u => s(y,u), fun _ _ h => (Sym2.congr_right).mp h⟩
  have eq : (graphCutEdges H S).filter (fun e => y ∈ e) = (S.filter fun u => H.Adj y u).map f := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [mem_filter,on_cut,Sym2.mem_iff,mem_map]
      constructor
      · rintro ⟨⟨h,diff⟩,rfl|rfl⟩
        · exact ⟨v,⟨by tauto,h⟩,rfl⟩
        · exact ⟨u,⟨by tauto,h.symm⟩,Sym2.eq_swap⟩
      · rintro ⟨x,⟨hx,h⟩,eq⟩
        change s(y,x)=s(u,v) at eq
        have rev := h.symm
        rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
  rw [eq,card_map]

private theorem ends_simple {A : Type*} (H : SimpleGraph A) (e f : H.edgeSet)
    (h : graphEdgeEnds H e = graphEdgeEnds H f ∨ graphEdgeEnds H e = (graphEdgeEnds H f).swap) :
    e=f := by
  apply Subtype.ext
  calc
    e.val = s((graphEdgeEnds H e).1,(graphEdgeEnds H e).2) := e.val.out_eq.symm
    _ = s((graphEdgeEnds H f).1,(graphEdgeEnds H f).2) := by
      rcases h with h|h
      · rw [h]
      · rw [h]; exact Sym2.eq_swap
    _ = f.val := f.val.out_eq

/-- The edges of the boundary cut equal the edges of the ambient cut plus two
for each ambient edge inside the image which the embedded graph omits. -/
theorem ambient_cut_identity (inc : G.Copy R) {d k : ℕ} (reg : R.IsRegularOfDegree d)
    (hd : G.maxDegree ≤ d) (part : V → Option (Fin k)) (X : Finset V)
    (whole : WholeParts part X) :
    ((graphCutEdges (boundaryGraph G d part) (originalLift X)).card : ℤ) =
      (graphCutEdges R (X.map inc.toEmbedding)ᶜ).card +
        2 * ((inducedEdgeCount R (X.map inc.toEmbedding) : ℤ) - inducedEdgeCount G X) := by
  rw [cut_after_deletion G part whole,←graphEdgeEnds_cutSize,completion_cut_identity G d hd,
    cut_compl,←graphEdgeEnds_cutSize,Cuts.regular_cut _ _ (d:ℤ) (fun v _ => by
      rw [graphEdgeEnds_degree,reg.degree_eq]),graphEdgeEnds_internal,card_map]
  ring

/-- For an original vertex on the fifth side, the embedded boundary has at
most as many incident cut edges as the ambient regular graph. -/
theorem ambient_cut_degree (inc : G.Copy R) {d k : ℕ} (part : V → Option (Fin k))
    (X : Finset V) (y : V) (outside : y ∉ X) :
    ((graphCutEdges (boundaryGraph G d part) (originalLift X)).filter fun e => Sum.inl y ∈ e).card ≤
      ((graphCutEdges R (X.map inc.toEmbedding)ᶜ).filter fun e => inc y ∈ e).card := by
  rw [cut_compl,external_neighbors _ (originalLift X) (Sum.inl y) (by simpa [originalLift]),
    external_neighbors _ _ _ (by
      intro h
      obtain ⟨v,hv,eq⟩ := mem_map.mp h
      exact outside (inc.injective eq ▸ hv))]
  have left : ((originalLift X).filter fun u => (boundaryGraph G d part).Adj (Sum.inl y) u) =
      ((X.filter fun u => (exteriorGraph G part).Adj y u).map Function.Embedding.inl) := by
    ext u
    cases u <;> simp [originalLift]
    intro _
    rfl
  rw [left,card_map]
  rw [← card_map inc.toEmbedding (s := X.filter fun u => (exteriorGraph G part).Adj y u)]
  exact card_le_card (by
    rintro w hw
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
    obtain ⟨vx,adj⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_map_of_mem _ vx,inc.toHom.map_rel adj.1⟩)

/-- The original small part in §4.2 has positive slack in the actual boundary
cut at any three of its precontraction endpoints. -/
theorem original_small_part_slack {d k : ℕ} (hd : G.maxDegree ≤ d)
    (part : V → Option (Fin k)) {Y S : Finset V} (whole : WholeParts part S)
    (sub : Y ⊆ S) (large : 12 < S.card) (small : S.card ≤ d) (few : Y.card ≤ 3) :
    let B := graphCutEdges (boundaryGraph G d part) (originalLift S)
    0 < (B.card : ℤ) - 2 * ∑ y ∈ Y, ((B.filter fun e => Sum.inl y ∈ e).card : ℤ) := by
  dsimp only
  rw [cut_after_deletion G part whole]
  let H := deficiencyCompletion G d
  have h := Cuts.positive_slack_of_small_part (graphEdgeEnds H) (Y := originalLift Y) (S := originalLift S)
    (map_subset_map.mpr sub) (graphEdgeEnds_loopless _) (ends_simple _) (d:ℤ)
    (by
      rintro v hv
      obtain ⟨u,_,rfl⟩ := mem_map.mp hv
      rw [graphEdgeEnds_degree]
      exact_mod_cast deficiencyCompletion_degree_original G d hd u)
    (by simpa [originalLift]) (by simpa [originalLift]) 0 (by simpa [originalLift])
  simpa [graphEdgeEnds_cutDegree, graphEdgeEnds_cutSize, originalLift, H] using h

/-- If the fifth side is the small part, any at most three original vertices
and private leaves on that side leave strictly positive boundary slack. -/
theorem ambient_small_part_slack (inc : G.Copy R) {d k : ℕ} (reg : R.IsRegularOfDegree d)
    (hd : G.maxDegree ≤ d) (part : V → Option (Fin k)) {X Y : Finset V} (whole : WholeParts part X)
    (outside : Disjoint Y X) (L : Finset (Σ v, Fin (d-G.degree v)))
    (large : 12 < (X.map inc.toEmbedding)ᶜ.card) (small : (X.map inc.toEmbedding)ᶜ.card ≤ d)
    (few : Y.card+L.card ≤ 3) :
    let B := graphCutEdges (boundaryGraph G d part) (originalLift X)
    0 < (B.card : ℤ) - 2 * ∑ y ∈ Y, ((B.filter fun e => Sum.inl y ∈ e).card : ℤ) -
      2 * ∑ l ∈ L, ((B.filter fun e => Sum.inr l ∈ e).card : ℤ) := by
  let A := X.map inc.toEmbedding
  let B := graphCutEdges (boundaryGraph G d part) (originalLift X)
  have positive := Cuts.positive_slack_of_small_part (graphEdgeEnds R) (Y := Y.map inc.toEmbedding) (S := Aᶜ)
    (by
      rintro u hu
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hu
      simpa [A] using (disjoint_left.mp outside hv))
    (graphEdgeEnds_loopless _) (ends_simple _) (d:ℤ) (fun v _ => by rw [graphEdgeEnds_degree,reg.degree_eq])
    large (by exact_mod_cast small) L.card (by simpa)
  simp only [graphEdgeEnds_cutDegree,graphEdgeEnds_cutSize,sum_map] at positive
  have total : ((graphCutEdges R Aᶜ).card : ℤ) ≤ B.card := by
    have identity := ambient_cut_identity inc reg hd part X whole
    have inside : (inducedEdgeCount G X : ℤ) ≤ inducedEdgeCount R A := by exact_mod_cast inducedEdgeCount_le_map inc X
    change (B.card : ℤ) = (graphCutEdges R Aᶜ).card + 2 * ((inducedEdgeCount R A:ℤ)-inducedEdgeCount G X) at identity
    omega
  have orig : ∑ v ∈ Y, ((B.filter fun e => Sum.inl v ∈ e).card:ℤ) ≤
      ∑ v ∈ Y, (((graphCutEdges R Aᶜ).filter fun e => inc.toEmbedding v ∈ e).card:ℤ) := by
    apply sum_le_sum
    intro v hv
    exact_mod_cast ambient_cut_degree (d := d) inc part X v (disjoint_left.mp outside hv)
  have leaf : ∑ l ∈ L, ((B.filter fun e => Sum.inr l ∈ e).card:ℤ) ≤ L.card := by
    calc
      _ ≤ ∑ _l ∈ L, (1:ℤ) := by
        apply sum_le_sum
        intro l _
        have h : B.filter (fun e => Sum.inr l ∈ e) ⊆ (boundaryGraph G d part).incidenceFinset (.inr l) := by
          intro e he
          obtain ⟨hm,hi⟩ := mem_filter.mp he
          exact mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp (mem_filter.mp hm).1,hi⟩
        have n := card_le_card h
        rw [card_incidenceFinset_eq_degree,attachPrivateLeaves_degree_leaf] at n
        exact_mod_cast n
      _ = _ := by simp
  change 0 < (B.card:ℤ) - 2 * (∑ y ∈ Y, ((B.filter fun e => Sum.inl y ∈ e).card:ℤ)) -
    2 * (∑ l ∈ L, ((B.filter fun e => Sum.inr l ∈ e).card:ℤ))
  omega

end Overfull.BoundaryApplication
