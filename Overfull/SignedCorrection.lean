import Overfull.SignedEndCounts

/-! The improving two-colour switch in the first minimization of Section 3.1,
constructed from part parities and signed coverage in the original graph. -/

namespace Overfull.KempeSelection
open Finset SimpleGraph SignedTrail
open scoped Classical

private theorem signed_count {I : Type*} [DecidableEq I] (F P : Finset I) :
    (∑ x ∈ F, if x ∈ P then (1 : ℤ) else -1) =
      ((F ∩ P).card : ℤ) - (F \ P).card := by
  have pos : F.filter (fun x => x ∈ P) = F ∩ P := by ext; simp
  have neg : F.filter (fun x => x ∉ P) = F \ P := by ext; simp
  calc
    _ = ∑ x ∈ F, ((if x ∈ P then (1 : ℤ) else 0) - (if x ∉ P then 1 else 0)) := by
      apply sum_congr rfl
      intro x _
      by_cases h : x ∈ P <;> simp [h]
    _ = _ := by rw [sum_sub_distrib,← sum_filter,← sum_filter,pos,neg]; simp

variable {V C L : Type*} [DecidableEq C] [DecidableEq V] [DecidableEq L]
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem endSum_count {f : G.lineGraph.Coloring C} {a b : C} (S : Finset (End f a b))
    (lab : V → L) (j : V ⊕ L) (side : V → Bool) :
    endSum S lab j side =
      (((S.filter (fun x => label f a b lab x=j)) ∩ positiveEnds f a b side).card : ℤ) -
      ((S.filter (fun x => label f a b lab x=j)) \ positiveEnds f a b side).card := by
  rw [endSum,← sum_filter,signed_count]

private theorem even_endSum_iff {f : G.lineGraph.Coloring C} {a b : C}
    (S : Finset (End f a b)) (lab : V → L) (j : V ⊕ L) (side : V → Bool) :
    Even (endSum S lab j side) ↔ Even (S.filter (fun x => label f a b lab x=j)).card := by
  rw [endSum_count]
  let F := S.filter (fun x => label f a b lab x=j)
  let P := positiveEnds f a b side
  have pos : F.filter (fun x => x ∈ P) = F ∩ P := by ext; simp
  have neg : F.filter (fun x => x ∉ P) = F \ P := by ext; simp
  have sizes := card_filter_add_card_filter_not (s := F) (fun x => x ∈ P)
  rw [pos,neg] at sizes
  change Even (((F ∩ P).card : ℤ) - (F \ P).card) ↔ Even F.card
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨F.card / 2,by omega⟩
  · rintro ⟨k,hk⟩
    exact ⟨((F ∩ P).card : ℤ)-k,by omega⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem hit_other_iff {f f' : G.lineGraph.Coloring C} {a b : C} (S : Finset (End f a b))
    (values : ∀ e, f' e = switchedValue f a b S e) {c : C} (ca : c ≠ a) (cb : c ≠ b)
    (v : V) : hit f' v c ↔ hit f v c := by
  have keep (e : G.edgeSet) : f' e=c ↔ f e=c := by
    rw [values,switchedValue]
    split
    · have fixed : Equiv.swap a b c = c := Equiv.swap_apply_of_ne_of_ne ca cb
      exact ⟨fun eq => (Equiv.swap a b).injective (eq.trans fixed.symm),fun eq => eq ▸ fixed⟩
    · rfl
  simp only [hit, keep]

omit [DecidableRel G.Adj] in
theorem partScore_other {f f' : G.lineGraph.Coloring C} {a b : C} (S : Finset (End f a b))
    (values : ∀ e, f' e = switchedValue f a b S e) {c : C} (ca : c ≠ a) (cb : c ≠ b)
    (lab : V → L) (l : L) (side : V → Bool) : partScore f' c lab l side = partScore f c lab l side := by
  simp only [partScore,weightedCoverage,hit_other_iff S values ca cb]

/-- For an eligible pair of colours the theorem chooses the switch itself.
It reduces the first colour's signed coverage by two at the target, increases
the second's by two there, and preserves every earlier score, every original
part parity, and coverage of previously saturated vertices. -/
theorem native_correction (f : G.lineGraph.Coloring C) {a b : C} (ab : a ≠ b)
    (lab : V → L) (side : V → Bool) (t : L) (tracked : L → Prop) [DecidablePred tracked]
    (target : tracked t)
    (parity : ∀ l, Even (partScore f a lab l (fun _ => true) - partScore f b lab l (fun _ => true)))
    (earlier : ∀ l, tracked l → l ≠ t → partScore f a lab l side = partScore f b lab l side)
    (surplus : partScore f b lab t side < partScore f a lab t side) :
    ∃ f' : G.lineGraph.Coloring C,
      (partScore f a lab t side - partScore f' a lab t side = 2 ∧
       partScore f' b lab t side - partScore f b lab t side = 2) ∧
      (∀ l, tracked l → l ≠ t → ∀ c, partScore f' c lab l side = partScore f c lab l side) ∧
      (∀ l c, Even (partScore f' c lab l (fun _ => true) - partScore f c lab l (fun _ => true))) ∧
      (∀ v, (∀ c, hit f v c) → ∀ c, hit f' v c) ∧
      (∀ c, c ≠ a → c ≠ b → ∀ l, partScore f' c lab l side = partScore f c lab l side) := by
  let labels := label f a b lab
  let pos := positiveEnds f a b side
  let watched : V ⊕ L → Prop := Sum.elim (fun _ => False) tracked
  have even (j : V ⊕ L) : Even (atLabel labels j).card := by
    apply (even_endSum_iff univ lab j (fun _ => true)).mp
    cases j with
    | inl v => rw [full_double_endSum f ab]; exact ⟨0,rfl⟩
    | inr l => rw [full_real_endSum f ab]; exact parity l
  have same (j : V ⊕ L) (hj : watched j) (ne : j ≠ .inr t) :
      ((atLabel labels j) ∩ pos).card = ((atLabel labels j) \ pos).card := by
    cases j with
    | inl _ => exact hj.elim
    | inr l =>
      have zero := full_real_endSum f ab lab l side
      rw [earlier l hj (fun h => ne (congrArg Sum.inr h)),sub_self,endSum_count] at zero
      exact_mod_cast sub_eq_zero.mp zero
  have more : ((atLabel labels (.inr t)) \ pos).card < ((atLabel labels (.inr t)) ∩ pos).card := by
    have positive : 0 < endSum (univ : Finset (End f a b)) lab (.inr t) side := by
      rw [full_real_endSum f ab]; exact sub_pos.mpr surplus
    rw [endSum_count] at positive
    exact_mod_cast sub_pos.mp positive
  obtain ⟨S,closed,par,twice,preserve⟩ := correction_of_counts (reverse f a b) (reverse_inv f a b)
    (reverse_free f a b) labels pos (.inr t) watched target even same more
  obtain ⟨f',values⟩ := proper_switch f a b lab S closed (fun v => par (.inl v))
  have change := switched_real_endSum ab S closed values lab
  have two : endSum S lab (.inr t) side = 2 := twice
  have atTarget := change t side
  rw [two] at atTarget
  refine ⟨f',atTarget,?_,?_,?_,fun c ca cb l => partScore_other S values ca cb lab l side⟩
  · intro l hl ne c
    have z : endSum S lab (.inr l) side = 0 := preserve (.inr l) hl (fun h => ne (Sum.inr.inj h))
    have changes := change l side
    rw [z,sub_eq_zero,sub_eq_zero] at changes
    by_cases ca : c=a
    · exact ca ▸ changes.1.symm
    by_cases cb : c=b
    · exact cb ▸ changes.2
    · exact partScore_other S values ca cb lab l side
  · intro l c
    have evenChange := (even_endSum_iff S lab (.inr l) (fun _ => true)).mpr (par (.inr l))
    have h := change l (fun _ => true)
    by_cases ca : c=a
    · subst c
      rw [← h.1] at evenChange
      obtain ⟨k,hk⟩ := evenChange
      exact ⟨-k,by omega⟩
    by_cases cb : c=b
    · subst c
      rwa [h.2]
    · rw [partScore_other S values ca cb,sub_self]; exact ⟨0,rfl⟩
  · intro v hv c
    have both := double_covered_after ab S values v ⟨hv a,hv b⟩
    by_cases ca : c=a
    · exact ca ▸ both.1
    by_cases cb : c=b
    · exact cb ▸ both.2
    · exact (hit_other_iff S values ca cb v).mpr (hv c)

end Overfull.KempeSelection
