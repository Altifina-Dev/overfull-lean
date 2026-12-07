import Overfull.V64ContractionCounts

/-! The low-capacity old shores in the induced regular completion lemma.
The union of all such shores carries at most 256 missing incidences. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (G : Multigraph V E)

noncomputable def shorePotential (Δ : ℕ) (X : Finset V) : ℕ :=
  (∑ v ∈ X, (Δ - G.degree v)) + (G.boundaryEdges X).card

omit [Fintype V] [DecidableEq V] in
private theorem potential_identity {Δ : ℕ} (bound : ∀ v, G.degree v ≤ Δ) (X : Finset V) :
    G.shorePotential Δ X + 2*G.inducedEdgeCount X = Δ*X.card := by
  have h := G.sum_degree_shore X
  have bal : (∑ v ∈ X, (Δ-G.degree v)) + (∑ v ∈ X, G.degree v) = Δ*X.card := by
    rw [← sum_add_distrib]
    simp [Nat.sub_add_cancel (bound _),Nat.mul_comm]
  unfold shorePotential
  omega

omit [Fintype V] in
private theorem potential_subadd (Δ : ℕ) (S T : Finset V) :
    G.shorePotential Δ (S ∪ T) ≤ G.shorePotential Δ S + G.shorePotential Δ T ∧
    G.shorePotential Δ (S \ T) ≤ G.shorePotential Δ S + G.shorePotential Δ T := by
  classical
  have crossUnion : G.boundaryEdges (S ∪ T) ⊆ G.boundaryEdges S ∪ G.boundaryEdges T := by
    intro e
    simp only [boundaryEdges,mem_filter,mem_univ,true_and,mem_union,crosses_iff_ends]
    tauto
  have crossDiff : G.boundaryEdges (S \ T) ⊆ G.boundaryEdges S ∪ G.boundaryEdges T := by
    intro e
    simp only [boundaryEdges,mem_filter,mem_univ,true_and,mem_union,crosses_iff_ends,mem_sdiff]
    tauto
  have cut := card_union_le (G.boundaryEdges S) (G.boundaryEdges T)
  have sumU : (∑ v ∈ S ∪ T, (Δ-G.degree v)) + (∑ v ∈ S ∩ T, (Δ-G.degree v)) =
      (∑ v ∈ S, (Δ-G.degree v)) + ∑ v ∈ T, (Δ-G.degree v) := sum_union_inter
  have sumD : (∑ v ∈ S \ T, (Δ-G.degree v)) ≤ ∑ v ∈ S, (Δ-G.degree v) :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (by simp)
  have cu := (card_le_card crossUnion).trans cut
  have cd := (card_le_card crossDiff).trans cut
  unfold shorePotential
  omega

omit [Fintype V] [DecidableEq V] in
private theorem potential_small_order {Δ r : ℕ} (cap : G.MultiplicityLE r)
    (bound : ∀ v, G.degree v ≤ Δ) (S : Finset V) (ne : S.Nonempty) (small : r*S.card ≤ Δ) :
    Δ ≤ G.shorePotential Δ S := by
  have count := G.twice_inducedEdgeCount_le cap S
  have eq := G.potential_identity bound S
  have pos := card_pos.mpr ne
  have p : S.card-1+1 = S.card := by omega
  have mult := Nat.mul_le_mul_right (S.card-1) small
  have d := congrArg (fun x : ℕ => Δ*x) p
  simp only [Nat.mul_add,Nat.mul_one] at d
  omega

/-- All old vertices belonging to a shore of potential at most 64. -/
noncomputable def markedVertices (Δ : ℕ) : Finset V :=
  univ.filter (fun v => ∃ X : Finset V, v ∈ X ∧ G.shorePotential Δ X ≤ 64)

/-- The marking in Lemma 7.2 needs at most 256 missing incidences whenever
the order is below 5Δ/r and Δ exceeds 320. -/
theorem marked_deficiency {Δ r : ℕ} (cap : G.MultiplicityLE r) (bound : ∀ v, G.degree v ≤ Δ)
    (order : r*Fintype.card V < 5*Δ) (large : 320 < Δ) :
    ∑ v ∈ G.markedVertices Δ, (Δ - G.degree v) ≤ 256 := by
  classical
  let M := G.markedVertices Δ
  let p := G.shorePotential Δ
  have start : p ∅ = 0 := by
    simp [p,shorePotential,boundaryEdges,crosses_iff_ends]
  have run : ∀ fuel j : ℕ, j+fuel=5 → ∀ S : Finset V,
      p S ≤ 64*j → j*Δ ≤ r*S.card → ∃ A : Finset V, M ⊆ A ∧ p A ≤ 256 := by
    intro fuel
    induction fuel with
    | zero =>
      intro j stop S _ mass
      have n := Nat.mul_le_mul_left r (card_le_univ S)
      have atEnd : j = 5 := by omega
      rw [atEnd] at mass
      omega
    | succ k ih =>
      intro j atStage S low mass
      by_cases cover : M ⊆ S
      · exact ⟨S,cover,by omega⟩
      obtain ⟨v,hv,vs⟩ := not_subset.mp cover
      obtain ⟨X,vx,cost⟩ := (mem_filter.mp hv).2
      have nonempty : (X \ S).Nonempty := ⟨v,mem_sdiff.mpr ⟨vx,vs⟩⟩
      have add := G.potential_subadd Δ S X
      have diff := (G.potential_subadd Δ X S).2
      change p X ≤ 64 at cost
      change p (X \ S) ≤ p X + p S at diff
      have cheap : p (X \ S) ≤ 320 := by omega
      have many : Δ < r*(X \ S).card := by
        by_contra! h
        have high := G.potential_small_order cap bound _ nonempty h
        change Δ ≤ p (X \ S) at high
        omega
      have sz : (X \ S).card + S.card = (S ∪ X).card := by rw [card_sdiff_add_card,union_comm]
      have exactSize := congrArg (fun a : ℕ => r*a) sz
      simp only [Nat.mul_add] at exactSize
      have next : p (S ∪ X) ≤ 64*(j+1) := by
        have hh : p (S ∪ X) ≤ p S + p X := add.1
        omega
      apply ih (j+1) (by omega) (S ∪ X) next
      rw [Nat.add_mul,Nat.one_mul]
      omega
  obtain ⟨A,sub,low⟩ := run 5 0 rfl ∅ (by simp [start]) (by simp)
  have cmp : (∑ v ∈ M, (Δ-G.degree v)) ≤ ∑ v ∈ A, (Δ-G.degree v) :=
    sum_le_sum_of_subset_of_nonneg sub (by simp)
  change _ + (G.boundaryEdges A).card ≤ 256 at low
  exact cmp.trans (by omega)

end Overfull.V64.Multigraph
