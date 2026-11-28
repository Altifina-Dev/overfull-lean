import Overfull.BoundaryFiveShore

/-! Selecting the circuit that absorbs the exceptional five-label system
from the strict slack of the native cut. -/

namespace Overfull.BoundaryApplication

open Finset SimpleGraph
open scoped Classical

variable {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]

private theorem touch_bound (B : Finset (Sym2 V)) (Y : Finset V) :
    (B.filter (fun e => ∃ v ∈ Y, v ∈ e)).card ≤ ∑ v ∈ Y, (B.filter fun e => v∈e).card := by
  apply (card_le_card ?_).trans (card_biUnion_le (s := Y) (t := fun v => B.filter fun e => v∈e))
  intro e he
  obtain ⟨eb,v,vy,ve⟩ := mem_filter.mp he
  exact mem_biUnion.mpr ⟨v,vy,mem_filter.mpr ⟨eb,ve⟩⟩

/-- A positive marked cut contains a visiting circuit whose incidences avoid
every marked vertex. The map assigns each physical cut edge to its compatible
circuit, or to the exceptional residual system. -/
theorem circuit_avoiding_marks (B : Finset (Sym2 V)) (Y : Finset V) (owner : Sym2 V → Option I)
    (residual : ∀ e ∈ B, owner e=none → ∃ v∈Y, v∈e)
    (two : ∀ i, (B.filter (fun e => owner e=some i)).card≤2)
    (slack : 0 < (B.card:ℤ) - 2*∑ v∈Y, ((B.filter fun e => v∈e).card:ℤ)) :
    ∃ i, (B.filter (fun e => owner e=some i)).Nonempty ∧
      ∀ e ∈ B, owner e=some i → ∀ v∈Y, v∉e := by
  classical
  let bad := B.filter (fun e => ∃ v ∈ Y, v∈e)
  have small := touch_bound B Y
  change bad.card ≤ _ at small
  have strict : 2*bad.card < B.card := by
    rw [←Nat.cast_sum] at slack
    omega
  by_contra! fail
  have bound (j : Option I) :
      (B.filter (fun e => owner e=j)).card ≤ 2*(bad.filter (fun e => owner e=j)).card := by
    cases j with
    | none =>
      have same : B.filter (fun e => owner e=none)=bad.filter (fun e => owner e=none) := by
        ext e
        simp only [bad,mem_filter]
        exact ⟨fun ⟨eb,eq⟩ => ⟨⟨eb,residual e eb eq⟩,eq⟩,fun h => ⟨h.1.1,h.2⟩⟩
      rw [same]; omega
    | some i =>
      by_cases used : (B.filter (fun e => owner e=some i)).Nonempty
      · obtain ⟨e,eb,eq,v,vy,ve⟩ := fail i used
        have pos : 0 < (bad.filter (fun e => owner e=some i)).card :=
          card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨eb,v,vy,ve⟩,eq⟩⟩
        have cap := two i
        omega
      · simp [not_nonempty_iff_eq_empty.mp used]
  have count (A : Finset (Sym2 V)) : (∑ j, (A.filter (fun e => owner e=j)).card)=A.card := by
    have h := sum_fiberwise A owner (fun _ => (1:ℕ))
    simpa using h
  have all := sum_le_sum (s := univ) (fun j _ => bound j)
  rw [←mul_sum,count,count] at all
  omega

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k d : ℕ}

/-- Four physical cut edges at the leaf label cannot all be supported by
three private leaves. Thus the exceptional five-label system in the general
order argument has an original vertex outside the four original shores. -/
theorem fifth_has_original (part : V → Option (Fin k)) (X : Finset V)
    (B : Finset (Sym2 (LeafVertices fun v => d-G.degree v))) (edges : B ⊆ (boundaryGraph G d part).edgeFinset)
    (four : 4≤B.card) (Y : Finset (LeafVertices fun v => d-G.degree v)) (few : Y.card≤3)
    (outside : Disjoint Y (originalLift X)) (mark : ∀ e∈B, ∃ v∈Y, v∈e) :
    X≠univ := by
  intro eq
  subst X
  let J := boundaryGraph G d part
  have atMost (v : LeafVertices fun w => d-G.degree w) (vy : v∈Y) :
      (B.filter (fun e => v∈e)).card≤1 := by
    cases v with
    | inl w => exact (disjoint_left.mp outside vy (by simp [originalLift])).elim
    | inr w =>
      have sub : B.filter (fun e => Sum.inr w ∈ e) ⊆ J.incidenceFinset (.inr w) := by
        intro e he
        exact mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp (edges (mem_filter.mp he).1),(mem_filter.mp he).2⟩
      have n := card_le_card sub
      rwa [card_incidenceFinset_eq_degree,attachPrivateLeaves_degree_leaf] at n
  have all := touch_bound B Y
  rw [filter_true_of_mem mark] at all
  have row := sum_le_sum (s := Y) (fun v hv => atMost v hv)
  simp only [sum_const,smul_eq_mul,mul_one] at row
  omega

end Overfull.BoundaryApplication
