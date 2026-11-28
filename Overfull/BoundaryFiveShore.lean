import Overfull.AmbientBoundaryCuts

/-! Finding an absorbable label before contraction, in the two order ranges. -/

namespace Overfull.BoundaryApplication

open Finset SimpleGraph
open scoped Classical

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} [DecidableRel G.Adj] {R : SimpleGraph W} [DecidableRel R.Adj]
  {d k : ℕ} (part : V → Option (Fin k))

/-- For every five-label assignment with zero adjusted targets and a genuine
original vertex on the leaf side, there is a label where marking at most three
precontraction vertices leaves positive slack. The fifth label includes all
private leaves. -/
def FiveShoreSlack (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (part : V → Option (Fin k)) : Prop :=
  ∀ (S : Fin 4 → Finset V), (∀ i, WholeParts part (S i)) →
    (∀ i j, i ≠ j → Disjoint (S i) (S j)) →
    (∀ i, 12 < (S i).card ∧ Even (S i).card) →
    let X := univ.biUnion S
    X ≠ univ →
    (∃ i, ∀ Y ⊆ S i, Y.card ≤ 3 →
      let B := graphCutEdges (boundaryGraph G d part) (originalLift (S i))
      0 < (B.card:ℤ) - 2 * ∑ y ∈ Y, ((B.filter fun e => Sum.inl y ∈ e).card:ℤ)) ∨
    (∀ Y : Finset V, Disjoint Y X → ∀ L : Finset (Σ v, Fin (d-G.degree v)), Y.card+L.card ≤ 3 →
      let B := graphCutEdges (boundaryGraph G d part) (originalLift X)
      0 < (B.card:ℤ) - 2 * ∑ y ∈ Y, ((B.filter fun e => Sum.inl y ∈ e).card:ℤ) -
        2 * ∑ l ∈ L, ((B.filter fun e => Sum.inr l ∈ e).card:ℤ))

omit [Fintype V] in
private theorem four_mass (S : Fin 4 → Finset V) (dis : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    (univ.biUnion S).card = ∑ i, (S i).card :=
  card_biUnion (fun i _ j _ ij => dis i j ij)

/-- At the general degree threshold the smallest of the four original shores
works. Its cut is measured in the private-leaf graph itself. -/
theorem general_five_shore_slack (hd : G.maxDegree ≤ d)
    (threshold : 2*((Fintype.card V-1)/8) ≤ d) : FiveShoreSlack G d part := by
  intro S whole dis sizes X proper
  obtain ⟨i,_,least⟩ := exists_min_image (univ : Finset (Fin 4)) (fun i => (S i).card) univ_nonempty
  have mass := four_mass S dis
  have sum := sum_le_sum (s := univ) (fun j hj => least j hj)
  have count : 4*(S i).card ≤ X.card := by
    simpa [X,mass,mul_comm] using sum
  have strict : X.card < Fintype.card V := by
    simpa using card_lt_card (ssubset_univ_iff.mpr proper)
  have bound := four_block_bound (Nat.even_iff.mp (sizes i).2) (by omega : 4*(S i).card+1 ≤ Fintype.card V) threshold
  exact Or.inl ⟨i, fun _ sub few => original_small_part_slack hd part (whole i) sub (sizes i).1 bound few⟩

/-- In the regular range the smallest shore may be the complement of the
embedded original shores. Its marked incidences are measured in the boundary
graph of the critical subgraph. -/
theorem regular_five_shore_slack (inc : G.Copy R) (reg : R.IsRegularOfDegree d)
    (hd : G.maxDegree ≤ d) (even : Fintype.card W % 2=0)
    (threshold : 2*(Fintype.card W/10) ≤ d) (missing : Fintype.card V+13 ≤ Fintype.card W) :
    FiveShoreSlack G d part := by
  intro S whole dis sizes X _
  obtain ⟨i,_,least⟩ := exists_min_image (univ : Finset (Fin 4)) (fun i => (S i).card) univ_nonempty
  let A := X.map inc.toEmbedding
  have mass := four_mass S dis
  have sum := sum_le_sum (s := univ) (fun j hj => least j hj)
  have count : 4*(S i).card ≤ X.card := by simpa [X,mass,mul_comm] using sum
  have complement : Aᶜ.card + X.card = Fintype.card W := by
    have bound := card_le_univ A
    rw [card_compl,show A.card=X.card from card_map _]
    rw [show A.card=X.card from card_map _] at bound
    omega
  by_cases small : (S i).card ≤ Aᶜ.card
  · have bound := five_block_bound (Nat.even_iff.mp (sizes i).2) (by omega : 5*(S i).card ≤ Fintype.card W) threshold
    exact Or.inl ⟨i,fun _ sub few => original_small_part_slack hd part (whole i) sub (sizes i).1 bound few⟩
  · have xEven : Even X.card := by
      change Even (univ.biUnion S).card
      rw [mass]
      have ev (T : Finset (Fin 4)) : Even (∑ j ∈ T, (S j).card) := by
        induction T using Finset.induction_on with
        | empty => simp
        | insert j T absent ih => rw [sum_insert absent]; exact (sizes j).2.add ih
      exact ev univ
    have sideEven : Aᶜ.card % 2=0 := by have := Nat.even_iff.mp xEven; omega
    have bound := five_block_bound sideEven (by omega : 5*Aᶜ.card ≤ Fintype.card W) threshold
    have room : 12<Aᶜ.card := by have := card_le_univ X; omega
    have good : WholeParts part X := by
      intro j u v hu hv
      change u ∈ univ.biUnion S ↔ v ∈ univ.biUnion S
      simp only [mem_biUnion,mem_univ,true_and]
      exact exists_congr (fun i => whole i j u v hu hv)
    exact Or.inr (fun _ disjoint L few => ambient_small_part_slack inc reg hd part good disjoint L room bound few)

end Overfull.BoundaryApplication
