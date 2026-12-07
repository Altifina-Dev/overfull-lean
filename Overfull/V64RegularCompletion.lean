import Overfull.V64CompletionSplit
import Overfull.V64CompletionFeasible
import Overfull.V64CompletionPairing

/-! Lemma 7.2 of the multigraph manuscript, sufficiency. The missing
incidences of `L` are paired along paths of `L`, the auxiliary vertex `u`
is split into the `t` new vertices, and the resulting graph `H` is a
feasible `Δ`-regular multigraph of multiplicity at most `r` that induces
`L` on the old vertices and has the two properties of the lemma. -/

namespace Overfull.V64

open Finset Detachment
open scoped Classical

theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right,Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)]

private theorem mem_sdiff_of {α : Type*} {d : DecidableEq α} {s t : Finset α} {a : α} :
    a ∈ s \ t ↔ a ∈ s ∧ a ∉ t := mem_sdiff

private theorem mem_compl_of {α : Type*} {i : Fintype α} {d : DecidableEq α} {s : Finset α}
    {a : α} : a ∈ sᶜ ↔ a ∉ s := mem_compl

private theorem mem_insert_of {α : Type*} {d : DecidableEq α} {s : Finset α} {a b : α} :
    a ∈ insert b s ↔ a = b ∨ a ∈ s := mem_insert

/-- Lemma 7.2, sufficiency, with `λ₀ = 321`. -/
theorem regular_completion : RegularCompletionTheorem := by
  refine ⟨321,?_⟩
  intro D r hr hD qBig V E _ _ L feasible cap defBound
  obtain ⟨q,hq⟩ : ∃ q, q = evenOrder D r hr := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t, t = completionOrder D r hr (Fintype.card V) := ⟨_,rfl⟩
  rw [← ht] at defBound
  rw [← ht]
  rw [← hq] at qBig
  have qEven : Even q := by
    rw [hq]
    exact evenOrder_even D hr
  have capacity : D ≤ r * (q - 1) := by
    rw [hq]
    exact evenOrder_capacity D hr
  have pred : q * r < D + 3 * r := by
    rw [hq]
    exact evenOrder_predecessor D hr
  have tq : (Even (Fintype.card V) ∧ t = q) ∨ (¬ Even (Fintype.card V) ∧ t = q - 1) := by
    rw [ht,hq]
    unfold completionOrder
    by_cases even : Even (Fintype.card V)
    · exact Or.inl ⟨even,ite_eq_left even⟩
    · exact Or.inr ⟨even,ite_eq_right even⟩
  obtain ⟨c,hc⟩ := qEven
  have qt : q - 1 ≤ t ∧ t ≤ q := by
    rcases tq with ⟨_,eq⟩ | ⟨_,eq⟩ <;> omega
  have parity : t % 2 = Fintype.card V % 2 := by
    rcases tq with ⟨even,eq⟩ | ⟨odd,eq⟩
    · obtain ⟨k,hk⟩ := even
      omega
    · obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp odd
      omega
  have order : Even (Fintype.card V + t) := by
    rw [Nat.even_iff]
    omega
  have evenCap : Even (Fintype.card V) → D ≤ r * (t - 1) := by
    intro even
    rcases tq with ⟨_,eq⟩ | ⟨odd,_⟩
    · rw [eq]
      exact capacity
    · exact (odd even).elim
  have allCap : D ≤ r * t := capacity.trans (Nat.mul_le_mul_left r qt.1)
  obtain ⟨evenRest,ordBound⟩ :=
    L.completion_pair_capacity feasible defBound parity evenCap allCap
  obtain ⟨Pair,Single,_,_,e,few,split⟩ := L.exists_pairing hD feasible defBound
  obtain ⟨m,hm⟩ : ∃ m, t = m + 1 := ⟨t - 1,by omega⟩
  subst hm
  have hm1 : 1 ≤ m := by omega
  obtain ⟨k,hk⟩ : ∃ k, k = ((m+1) * D - L.deficiency D) / 2 := ⟨_,rfl⟩
  have twice : 2 * k = (m+1) * D - L.deficiency D := by
    rw [hk]
    exact Nat.two_mul_div_two_of_even evenRest
  have total : 2 * Fintype.card (Fin k) + L.deficiency D = (m+1) * D := by
    rw [Fintype.card_fin]
    omega
  have ordCap : Fintype.card (Fin k) ≤ r * (m+1).choose 2 := by
    have ch := two_mul_choose_two (m+1)
    have assoc : r * (m+1) * (m+1-1) = 2 * (r * (m+1).choose 2) := by
      rw [Nat.mul_assoc,← ch,Nat.mul_left_comm]
    rw [Fintype.card_fin]
    omega
  obtain ⟨f,hf⟩ := exists_split (L := L) (D := D) (Fin k) e hm1
  have cardW : Fintype.card (Fin (m+1)) = m + 1 := Fintype.card_fin _
  have deg := hf.degree (Equiv.refl (Fin (m+1))) total
  have single := hf.single (Equiv.refl (Fin (m+1))) few
  have bal := hf.balanced (Equiv.refl (Fin (m+1))) hm1 r
  refine ⟨V ⊕ Fin (m+1),E ⊕ Fin k ⊕ Missing L D,inferInstance,inferInstance,
    completion L D (splitAtt (Fin k) e f (Equiv.refl _)) (splitOrd (Fin k) f (Equiv.refl _))
      (hf.distinct (Equiv.refl _)),
    oldVertices V (Fin (m+1)),?_,?_,?_,?_,?_,?_,?_⟩
  · exact completion_induced L D _ _ _
  · have key : ∀ T : Finset (V ⊕ Fin (m+1)),
        (∀ x, x ∈ T ↔ x ∉ oldVertices V (Fin (m+1))) → T.card = m + 1 :=
      fun T hT => (card_of_compl_oldVertices hT).trans cardW
    exact key _ fun x => mem_compl_of
  · exact completion_regular L D _ _ _ feasible.1 deg
  · exact completion_feasible L D _ _ (hf.distinct (Equiv.refl _)) e (hf.apart (Equiv.refl _))
      hr cardW qBig qt pred capacity order feasible deg single split bal
  · exact completion_cap L D _ _ _ cap (hf.oldNew (Equiv.refl _) allCap)
      (hf.newNew (Equiv.refl _) ordCap)
  · intro S h1 h2
    have key : ∀ T : Finset (V ⊕ Fin (m+1)), (∀ x, x ∈ T ↔ x ∈ S ∧ x ∉ oldVertices V (Fin (m+1))) →
        2 ≤ T.card → 2 ≤ (newPart S).card := by
      intro T hT two
      rw [card_new_of_sdiff hT] at two
      exact two
    have other : ∀ T : Finset (V ⊕ Fin (m+1)), (∀ x, x ∈ T ↔ x ∉ S) →
        ∀ U : Finset (V ⊕ Fin (m+1)),
          (∀ x, x ∈ U ↔ x ∈ T ∧ x ∉ oldVertices V (Fin (m+1))) →
          2 ≤ U.card → (newPart S).card + 2 ≤ m + 1 := by
      intro T hT U hU two
      have c1 := card_new_of_sdiff hU
      have c2 := card_newPart_of_compl hT
      rw [cardW] at c2
      omega
    exact completion_large_cut L D _ _ (hf.distinct (Equiv.refl _)) e
      (hf.apart (Equiv.refl _)) hr cardW qBig qt pred capacity deg single split bal S
      (key _ (fun x => mem_sdiff_of) h1)
      (other _ (fun x => mem_compl_of) _ (fun x => mem_sdiff_of) h2)
  · intro small big S w sub _ wnot tight
    obtain ⟨u,rfl⟩ : ∃ u, w = Sum.inr u := by
      rcases w with v | u
      · exact (wnot (inl_mem_oldVertices v)).elim
      · exact ⟨u,rfl⟩
    have large : 320 < D := by
      have pos := Nat.le_mul_of_pos_right 321 hr
      omega
    have qLarge : 321 ≤ q - 1 := by
      have h := big.trans capacity
      rw [Nat.mul_comm] at h
      exact Nat.le_of_mul_le_mul_left h hr
    have order5 : Fintype.card V ≤ 5 * (m+1) := by
      have h : r * Fintype.card V < r * (5 * (q - 1)) := by
        calc r * Fintype.card V < 5 * D := small
          _ ≤ 5 * (r * (q - 1)) := Nat.mul_le_mul_left 5 capacity
          _ = r * (5 * (q - 1)) := Nat.mul_left_comm _ _ _
      have lt := Nat.lt_of_mul_lt_mul_left h
      omega
    exact completion_tight_vertex L D _ _ _ (by omega) cap feasible.1 small large order5 deg
      (hf.labels (Equiv.refl _))
      (hf.group_rounds (Equiv.refl _) .marked (L.markedVertices D) (fun eq => by cases eq)
        (groupOf_old_marked L D))
      (hf.group_rounds (Equiv.refl _) .low _ (fun eq => by cases eq) (groupOf_old_low L D))
      S _ (newPart_of_subset_old sub) u (fun x => mem_insert_of) tight

end Overfull.V64
