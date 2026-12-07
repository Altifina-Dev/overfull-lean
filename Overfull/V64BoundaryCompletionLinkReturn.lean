import Overfull.V64BoundaryStatement
import Overfull.V64BoundaryCompletionLinkStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Restoring all large links, the last step of the coloring alternative in
the proof of Theorem 4.1 (TeX lines 2673–2708): "Repeat for all large links to
obtain the coloring of `J`."

The set `Dt` consists of the copies of the large links. A coloring of the
detached graph `J*` is given on the copies of `J`, as in `LinkStep`. The links
are restored one after another by `restore_link`; the numerical conditions of
each step follow from the three bounds in the statement of Theorem 4.1, from
the bound `e(J)/Δ + 5` on the color classes, and from `|F| ≥ 8aΔ`. -/

namespace Overfull.V64

open Finset
open scoped Classical

namespace Multigraph

variable {V E : Type*} (J : Multigraph V E) {k : ℕ}

/-- The copy `e` belongs to the link `E_J(u,V_i)`: it joins `u` to a vertex of `V_i`. -/
def InLink (part : V → Option (Fin k)) (u : V) (i : Fin k) (e : E) : Prop :=
  ∃ v, part v = some i ∧ J.Joins u v e

/-- A copy lies in at most one link at a vertex of `U`. -/
theorem inLink_unique {part : V → Option (Fin k)} {u u' : V} {i i' : Fin k} {e : E}
    (hu : part u = none) (hu' : part u' = none) (h : J.InLink part u i e)
    (h' : J.InLink part u' i' e) : u = u' ∧ i = i' := by
  obtain ⟨v,pv,jv⟩ := h
  obtain ⟨v',pv',jv'⟩ := h'
  obtain ⟨_,_,only⟩ := J.incident_of_joins jv
  obtain ⟨incU',incV',_⟩ := J.incident_of_joins jv'
  have same : u' = u := by
    rcases only u' incU' with h | h
    · exact h
    · rw [h,pv] at hu'
      exact absurd hu' (Option.some_ne_none i)
  have sameV : v' = v := by
    rcases only v' incV' with h | h
    · rw [h,hu] at pv'
      exact absurd pv'.symm (Option.some_ne_none i')
    · exact h
  rw [sameV,pv] at pv'
  exact ⟨same.symm,Option.some.inj pv'⟩

/-- Restoring the links one after another. The set `S ⊆ Dt` of copies that
are still detached is a union of whole links. The numbers `m`, `n`, `r` are
those of `restore_link`. -/
theorem restore_links_of_bounds [Fintype V] [Fintype E] (part : V → Option (Fin k)) {D : ℕ}
    (Dt : Finset E) (m n r : ℕ)
    (hubs : ∀ e ∈ Dt, ∃ u i, part u = none ∧ J.InLink part u i e)
    (large : ∀ u i, part u = none → ∀ e ∈ Dt, J.InLink part u i e →
      8 * m ≤ (Dt.filter (J.InLink part u i)).card ∧
        2 * (r * (2 * n)) < (Dt.filter (J.InLink part u i)).card)
    (degree : ∀ v, part v ≠ none → J.degree v ≤ m) (mult : J.MultiplicityLE r) :
    ∀ (S : Finset E), S ⊆ Dt →
      (∀ u i, part u = none → ∀ e ∈ S, J.InLink part u i e →
        ∀ f ∈ Dt, J.InLink part u i f → f ∈ S) →
      ∀ c : E → Fin D, J.ProperDetached part S c →
      (∀ x, (univ.filter fun e => c e = x).card ≤ n) →
      ∃ c' : E → Fin D, J.Proper c' ∧
        (∀ x, (univ.filter fun e => c' e = x).card = (univ.filter fun e => c e = x).card) ∧
        (∀ w, part w = none → ∀ x, (∃ e, J.Incident w e ∧ c e = x) →
          ∃ e, J.Incident w e ∧ c' e = x) ∧
        ∀ x j, J.detachedCover part ∅ c' x j = J.detachedCover part S c x j := by
  suffices step : ∀ (N : ℕ) (S : Finset E), S.card = N → S ⊆ Dt →
      (∀ u i, part u = none → ∀ e ∈ S, J.InLink part u i e →
        ∀ f ∈ Dt, J.InLink part u i f → f ∈ S) →
      ∀ c : E → Fin D, J.ProperDetached part S c →
      (∀ x, (univ.filter fun e => c e = x).card ≤ n) →
      ∃ c' : E → Fin D, J.Proper c' ∧
        (∀ x, (univ.filter fun e => c' e = x).card = (univ.filter fun e => c e = x).card) ∧
        (∀ w, part w = none → ∀ x, (∃ e, J.Incident w e ∧ c e = x) →
          ∃ e, J.Incident w e ∧ c' e = x) ∧
        ∀ x j, J.detachedCover part ∅ c' x j = J.detachedCover part S c x j from
    fun S => step S.card S rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro S size subS closed c proper classes
    by_cases empty : S = ∅
    · subst empty
      exact ⟨c,(J.properDetached_empty part c).mp proper,fun _ => rfl,fun _ _ _ h => h,
        fun _ _ => rfl⟩
    obtain ⟨e,eS⟩ := nonempty_iff_ne_empty.mpr empty
    obtain ⟨u,i,hu,eLink⟩ := hubs e (subS eS)
    obtain ⟨F,hF⟩ : ∃ F : Finset E, F = S.filter (J.InLink part u i) := ⟨_,rfl⟩
    have memF (f : E) : f ∈ F ↔ f ∈ S ∧ J.InLink part u i f := by
      rw [hF,mem_filter]
    have subF : F ⊆ S := fun f hf => ((memF f).mp hf).1
    have eF : e ∈ F := (memF e).mpr ⟨eS,eLink⟩
    have whole : F = Dt.filter (J.InLink part u i) := by
      ext f
      rw [memF,mem_filter]
      exact ⟨fun h => ⟨subS h.1,h.2⟩,fun h => ⟨closed u i hu e eS eLink f h.1 h.2,h.2⟩⟩
    obtain ⟨row,col⟩ := large u i hu e (subS eS) eLink
    rw [← whole] at row col
    obtain ⟨c₁,proper₁,_,_,_,classes₁,covers₁,cover₁⟩ := J.restore_link part S F subF u i hu
      (fun f hf => ((memF f).mp hf).2) c proper m n r ⟨e,eF⟩
      (fun v pv => degree v (by rw [pv]; exact Option.some_ne_none i)) row (mult u) classes col
    have smaller : (S \ F).card < N := by
      rw [← size]
      exact card_lt_card (sdiff_ssubset subF ⟨e,eF⟩)
    have closed₁ : ∀ u' i', part u' = none → ∀ g ∈ S \ F, J.InLink part u' i' g →
        ∀ f ∈ Dt, J.InLink part u' i' f → f ∈ S \ F := by
      intro u' i' hu' g hg gLink f fDt fLink
      obtain ⟨gS,gF⟩ := mem_sdiff.mp hg
      refine mem_sdiff.mpr ⟨closed u' i' hu' g gS gLink f fDt fLink,fun fF => ?_⟩
      obtain ⟨uu,ii⟩ := J.inLink_unique hu hu' ((memF f).mp fF).2 fLink
      rw [← uu,← ii] at gLink
      exact gF ((memF g).mpr ⟨gS,gLink⟩)
    obtain ⟨c',proper',classes',covers',cover'⟩ := ih (S \ F).card smaller (S \ F) rfl
      (sdiff_subset.trans subS) closed₁ c₁ proper₁ (fun x => (classes₁ x).trans_le (classes x))
    exact ⟨c',proper',fun x => (classes' x).trans (classes₁ x),
      fun w pw x h => covers' w pw x (covers₁ w pw x h),
      fun x j => (cover' x j).trans (cover₁ x j)⟩

/-- **Restoring the large links** (TeX lines 2673–2708). The copies of `Dt`
are those of the large links: each joins a vertex `u ∈ U` to some `V_i`, and
its link `Dt ∩ E_J(u,V_i)` has at least `8aΔ` copies. The hypotheses
`lowDegree` and `fewEdges` are the bounds `d_J(v) ≤ aΔ` for `v ∉ U` and
`r e(J) ≤ aΔ²` of Theorem 4.1, `ratio` is the condition "for large `Δ/r`" under
which `2aΔ + 10r < 4aΔ`, and `sizes` is the bound `e(J)/Δ + 5` on the color
classes obtained by balancing.

A proper coloring of the detached graph then gives a proper coloring of `J`
with the same class sizes. Every color that covered a vertex of `U` still
covers it, and it covers as many vertices of each `V_i` as it covered
vertices with label `i` in the detached graph. -/
theorem restore_large_links [Fintype V] [Fintype E] (part : V → Option (Fin k)) {D r : ℕ}
    {a : ℝ} (hD : 0 < D) (Dt : Finset E)
    (hubs : ∀ e ∈ Dt, ∃ u i, part u = none ∧ J.InLink part u i e)
    (large : ∀ u i, part u = none → ∀ e ∈ Dt, J.InLink part u i e →
      8 * a * D ≤ ((Dt.filter (J.InLink part u i)).card : ℝ))
    (lowDegree : ∀ v, part v ≠ none → (J.degree v : ℝ) ≤ a * D)
    (mult : J.MultiplicityLE r)
    (fewEdges : (r : ℝ) * Fintype.card E ≤ a * (D : ℝ) ^ 2)
    (ratio : 5 * (r : ℝ) < a * D)
    (c : E → Fin D) (proper : J.ProperDetached part Dt c)
    (sizes : ∀ x, ((univ.filter fun e => c e = x).card : ℝ) ≤ (Fintype.card E : ℝ) / D + 5) :
    ∃ c' : E → Fin D, J.Proper c' ∧
      (∀ x, (univ.filter fun e => c' e = x).card = (univ.filter fun e => c e = x).card) ∧
      (∀ w, part w = none → ∀ x, (∃ e, J.Incident w e ∧ c e = x) →
        ∃ e, J.Incident w e ∧ c' e = x) ∧
      ∀ x j, (univ.filter fun v => part v = some j ∧ ∃ e, J.Incident v e ∧ c' e = x).card =
        J.detachedCover part Dt c x j := by
  have Dpos : (0 : ℝ) < D := by exact_mod_cast hD
  have rNonneg : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have aD : 0 ≤ a * D := by linarith
  obtain ⟨m,hm⟩ : ∃ m : ℕ, m = (univ.filter fun v => part v ≠ none).sup J.degree := ⟨_,rfl⟩
  obtain ⟨n,hn⟩ : ∃ n : ℕ,
      n = (univ : Finset (Fin D)).sup fun x => (univ.filter fun e => c e = x).card := ⟨_,rfl⟩
  have mLe : (m : ℝ) ≤ a * D := by
    by_cases some : (univ.filter fun v => part v ≠ none).Nonempty
    · obtain ⟨v,hv,eq⟩ := Finset.exists_mem_eq_sup _ some J.degree
      rw [hm,eq]
      exact lowDegree v (mem_filter.mp hv).2
    · rw [not_nonempty_iff_eq_empty] at some
      rw [hm,some,sup_empty]
      simpa using aD
  have nLe : (n : ℝ) ≤ (Fintype.card E : ℝ) / D + 5 := by
    have nonempty : (univ : Finset (Fin D)).Nonempty := ⟨⟨0,hD⟩,mem_univ _⟩
    obtain ⟨x,_,eq⟩ := Finset.exists_mem_eq_sup _ nonempty
      fun x => (univ.filter fun e => c e = x).card
    rw [hn,eq]
    exact sizes x
  have perD : (r : ℝ) * ((Fintype.card E : ℝ) / D) ≤ a * D := by
    rw [← mul_div_assoc,div_le_iff₀ Dpos]
    calc (r : ℝ) * Fintype.card E ≤ a * (D : ℝ) ^ 2 := fewEdges
      _ = a * D * D := by ring
  have largeNat : ∀ u i, part u = none → ∀ e ∈ Dt, J.InLink part u i e →
      8 * m ≤ (Dt.filter (J.InLink part u i)).card ∧
        2 * (r * (2 * n)) < (Dt.filter (J.InLink part u i)).card := by
    intro u i hu e eDt eLink
    have big := large u i hu e eDt eLink
    constructor
    · have real : ((8 * m : ℕ) : ℝ) ≤ ((Dt.filter (J.InLink part u i)).card : ℝ) := by
        push_cast
        linarith
      exact_mod_cast real
    · have rn : (r : ℝ) * n ≤ (r : ℝ) * ((Fintype.card E : ℝ) / D) + 5 * r := by
        calc (r : ℝ) * n ≤ (r : ℝ) * ((Fintype.card E : ℝ) / D + 5) :=
              mul_le_mul_of_nonneg_left nLe rNonneg
          _ = (r : ℝ) * ((Fintype.card E : ℝ) / D) + 5 * r := by ring
      have real : ((2 * (r * (2 * n)) : ℕ) : ℝ) <
          ((Dt.filter (J.InLink part u i)).card : ℝ) := by
        push_cast
        linarith
      exact_mod_cast real
  have degreeNat : ∀ v, part v ≠ none → J.degree v ≤ m := by
    intro v pv
    rw [hm]
    exact Finset.le_sup (f := J.degree) (mem_filter.mpr ⟨mem_univ v,pv⟩)
  have classesNat : ∀ x, (univ.filter fun e => c e = x).card ≤ n := by
    intro x
    rw [hn]
    exact Finset.le_sup (f := fun x => (univ.filter fun e => c e = x).card) (mem_univ x)
  obtain ⟨c',proper',classes',covers',cover'⟩ := J.restore_links_of_bounds part Dt m n r hubs
    largeNat degreeNat mult Dt (subset_refl Dt) (fun _ _ _ _ _ _ f fDt _ => fDt) c proper
    classesNat
  refine ⟨c',proper',classes',covers',fun x j => ?_⟩
  rw [← cover' x j]
  unfold detachedCover
  have noEnds : J.detachedEnds part ∅ c' x j = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    exact notMem_empty e (J.mem_detachedEnds.mp he).1
  rw [noEnds,card_empty,Nat.add_zero]
  congr 1
  ext v
  rw [J.mem_coveredRecipients,mem_filter]
  constructor
  · rintro ⟨_,pv,e,inc,ce⟩
    exact ⟨pv,e,inc,notMem_empty e,ce⟩
  · rintro ⟨pv,e,inc,_,ce⟩
    exact ⟨mem_univ v,pv,e,inc,ce⟩

/-- The coloring of `J` at the end of the proof of Theorem 4.1. If, in
addition to the hypotheses of `restore_large_links`, every color covers `U`
and the number of vertices with label `i` that it covers in the detached graph
has the parity of `|V_i|`, then the restored coloring is proper, every color
covers `U`, and every color misses an even number of vertices of each `V_i`. -/
theorem coloring_of_detached [Fintype V] [Fintype E] (part : V → Option (Fin k)) {D r : ℕ}
    {a : ℝ} (hD : 0 < D) (Dt : Finset E)
    (hubs : ∀ e ∈ Dt, ∃ u i, part u = none ∧ J.InLink part u i e)
    (large : ∀ u i, part u = none → ∀ e ∈ Dt, J.InLink part u i e →
      8 * a * D ≤ ((Dt.filter (J.InLink part u i)).card : ℝ))
    (lowDegree : ∀ v, part v ≠ none → (J.degree v : ℝ) ≤ a * D)
    (mult : J.MultiplicityLE r)
    (fewEdges : (r : ℝ) * Fintype.card E ≤ a * (D : ℝ) ^ 2)
    (ratio : 5 * (r : ℝ) < a * D)
    (c : E → Fin D) (proper : J.ProperDetached part Dt c)
    (sizes : ∀ x, ((univ.filter fun e => c e = x).card : ℝ) ≤ (Fintype.card E : ℝ) / D + 5)
    (coversU : ∀ w, part w = none → ∀ x, ∃ e, J.Incident w e ∧ c e = x)
    (parity : ∀ x j, J.detachedCover part Dt c x j % 2 =
      (univ.filter fun v => part v = some j).card % 2) :
    ∃ c' : E → Fin D, J.Proper c' ∧
      (∀ w, part w = none → ∀ x, ∃ e, J.Incident w e ∧ c' e = x) ∧
      ∀ j x, Even (univ.filter fun v => part v = some j ∧
        ¬ ∃ e, J.Incident v e ∧ c' e = x).card := by
  obtain ⟨c',proper',_,covers',cover'⟩ := J.restore_large_links part hD Dt hubs large lowDegree
    mult fewEdges ratio c proper sizes
  refine ⟨c',proper',fun w pw x => covers' w pw x (coversU w pw x),fun j x => ?_⟩
  have split := card_filter_add_card_filter_not (s := univ.filter fun v => part v = some j)
    (fun v => ∃ e, J.Incident v e ∧ c' e = x)
  have covered : ((univ.filter fun v => part v = some j).filter
      fun v => ∃ e, J.Incident v e ∧ c' e = x).card =
      (univ.filter fun v => part v = some j ∧ ∃ e, J.Incident v e ∧ c' e = x).card := by
    congr 1
    ext v
    simp only [mem_filter,mem_univ,true_and]
  have missed : ((univ.filter fun v => part v = some j).filter
      fun v => ¬ ∃ e, J.Incident v e ∧ c' e = x).card =
      (univ.filter fun v => part v = some j ∧ ¬ ∃ e, J.Incident v e ∧ c' e = x).card := by
    congr 1
    ext v
    simp only [mem_filter,mem_univ,true_and]
  have par := parity x j
  rw [← cover' x j] at par
  rw [covered,missed] at split
  rw [Nat.even_iff]
  omega

end Multigraph

end Overfull.V64
