import Overfull.V64FiveLabelsNotions
import Overfull.RepairClasses

/-! The two hypotheses of Lemma 4.3 in the paper's wording (lines 1630–1635 of
the TeX). "Eulerian means that every degree is even"; this is equivalent to
`ContractCircuit.EvenCuts`, by summing the degrees over one shore and
subtracting twice its internal edge count (lines 1876–1878). A forbidden
system is admissible if `2|Z ∩ B| ≤ |B|` for every edge cut `B` and every
forbidden part `Z`; this is `ContractCircuit.Admissible`. -/

namespace Overfull.V64.FiveLabels

open ContractCircuit
open scoped Classical
open private cut_score from Overfull.RepairClasses

variable {V P E : Type*}

/-- The multiplicity of a parallel class is its number of edges. -/
theorem card_parallelClass (A : System V P E) (es : Multiset E) (u v : V) :
    (parallelClass A es u v).card = classSize A es u v := by
  unfold parallelClass classSize
  rw [Multiset.countP_eq_card_filter]

/-- Each parallel class is monochromatic (line 1754). -/
theorem edgeColor_of_mem_parallelClass (A : System V P E) (es : Multiset E)
    (col : V → V → Bool) (coloring : ClassColoring col) {u v : V} {e : E}
    (he : e ∈ parallelClass A es u v) : edgeColor A col e = col u v := by
  unfold edgeColor
  rcases (Multiset.mem_filter.mp he).2 with ⟨l, r⟩ | ⟨l, r⟩
  · rw [l, r]
  · rw [l, r]
    exact coloring v u

/-- "Eulerian means that every degree is even" (line 1634). -/
def Eulerian (A : System V P E) (es : Multiset E) : Prop :=
  ∀ v, Even (labelDegree A es v)

/-- Lines 1876–1878. The size of an edge cut is the sum of the degrees over
one shore minus twice the number of edges inside the shore. -/
theorem cut_size_eq (A : System V P E) (es : Multiset E) (T : Finset V)
    (supported : ∀ e ∈ es, (A.left e).1 ∈ T ∧ (A.right e).1 ∈ T) (s : V → Bool) :
    slack A es s (fun _ => false) +
        2 * (es.countP (fun e => s (A.left e).1 = true ∧ s (A.right e).1 = true) : ℤ) =
      ((∑ v ∈ T.filter (fun v => s v = true), labelDegree A es v : ℕ) : ℤ) := by
  induction es using Multiset.induction_on with
  | empty => simp [slack, labelDegree, incidences_zero]
  | cons e es ih =>
    obtain ⟨hl, hr⟩ := supported e (Multiset.mem_cons_self _ _)
    have rest := ih (fun x hx => supported x (Multiset.mem_cons_of_mem hx))
    have sl : ∑ v ∈ T.filter (fun v => s v = true), (if (A.left e).1 = v then 1 else 0 : ℕ) =
        if s (A.left e).1 = true then 1 else 0 := by
      rw [Finset.sum_ite_eq]; simp [hl]
    have sr : ∑ v ∈ T.filter (fun v => s v = true), (if (A.right e).1 = v then 1 else 0 : ℕ) =
        if s (A.right e).1 = true then 1 else 0 := by
      rw [Finset.sum_ite_eq]; simp [hr]
    have step : slack A (e ::ₘ es) s (fun _ => false) =
        score (s (A.left e).1) (s (A.right e).1) false + slack A es s (fun _ => false) := by
      simp [slack]
    simp only [labelDegree, incidences_cons, Finset.sum_add_distrib, Multiset.countP_cons,
      sl, sr] at rest ⊢
    rw [step]
    push_cast at rest ⊢
    cases a : s (A.left e).1 <;> cases b : s (A.right e).1 <;> simp [score] <;> omega

private theorem even_finset_sum {α : Type*} (S : Finset α) (f : α → ℕ)
    (h : ∀ a ∈ S, Even (f a)) : Even (∑ a ∈ S, f a) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a S)).add
      (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))

/-- On a finite label set, every edge cut has even size if and only if every
degree is even (line 1634 and lines 1876–1878). -/
theorem evenCuts_iff_eulerian (A : System V P E) (es : Multiset E) (T : Finset V)
    (supported : ∀ e ∈ es, (A.left e).1 ∈ T ∧ (A.right e).1 ∈ T) :
    EvenCuts A es ↔ Eulerian A es := by
  constructor
  · intro even v
    by_cases hv : v ∈ T
    · have h := cut_size_eq A es T supported (atLabel v)
      have single : T.filter (fun x => atLabel v x = true) = {v} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton, atLabel, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hv, h⟩⟩
      rw [single, Finset.sum_singleton] at h
      obtain ⟨k, hk⟩ := even (atLabel v)
      rw [Nat.even_iff]
      omega
    · have zero : labelDegree A es v = 0 := by
        apply incidences_eq_zero
        intro e he
        obtain ⟨l, r⟩ := supported e he
        exact ⟨fun h => hv (h ▸ l), fun h => hv (h ▸ r)⟩
      rw [zero]
      exact ⟨0, rfl⟩
  · intro eul s
    have h := cut_size_eq A es T supported s
    obtain ⟨m, hm⟩ := even_finset_sum (T.filter (fun v => s v = true)) (labelDegree A es)
      (fun v _ => eul v)
    rw [hm] at h
    exact ⟨m - es.countP (fun e => s (A.left e).1 = true ∧ s (A.right e).1 = true), by
      push_cast at h; omega⟩

/-- Lines 1631–1633. A forbidden system is admissible if and only if
`2|Z ∩ B| ≤ |B|` for every edge cut `B` and every forbidden part `Z`, where an
incidence of `Z` is identified with its edge. -/
theorem admissible_iff (A : System V P E) (es : Multiset E) :
    Admissible A es ↔ ∀ (s : V → Bool) (p : Port V P),
      2 * ((RepairClasses.cut A es s).filter (ColorCircuits.Hits A p)).card ≤
        (RepairClasses.cut A es s).card := by
  constructor
  · intro adm s p
    have h := adm s p
    rw [cut_score] at h
    omega
  · intro h s p
    rw [cut_score]
    have := h s p
    omega

end Overfull.V64.FiveLabels
