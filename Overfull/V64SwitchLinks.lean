import Overfull.V64MatchingDistribution
import Overfull.V64Balance

/-! Links at the exceptional vertices of a multigraph whose other vertices carry
labels. This is the vocabulary of the subsection "The matching distribution and
parity switches" in the proof of Theorem 4.1 (TeX lines 2060–2086): the link
`E_J(u,V_i)`, its proportion `a_i(u)`, large links, the copies outside the large
links, the private ends of the detached graph, and the auxiliary graph `Q₀` of
inequality (4.2).

A labelling is a function `lab : W → Option (Fin k)`. The value `none` marks the
exceptional set `U` and `some i` marks the label `i`. -/

set_option autoImplicit false

namespace Overfull.V64

open Finset
open scoped Classical

namespace Multigraph

section Ends

variable {W F : Type*} (H : Multigraph W F)

/-- The end of the copy `e` other than `u`. For a copy that does not meet `u`
the value is the first end of `e`. -/
noncomputable def otherEnd (u : W) (e : F) : W :=
  if (H.ends e).1 = u then (H.ends e).2 else (H.ends e).1

theorem otherEnd_incident (u : W) (e : F) : H.Incident (H.otherEnd u e) e := by
  unfold otherEnd
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem otherEnd_ne {u : W} {e : F} (h : H.Incident u e) : H.otherEnd u e ≠ u := by
  unfold otherEnd
  split_ifs with first
  · intro eq
    exact H.loopless e (first.trans eq.symm)
  · rcases h with h | h
    · exact fun _ => first h.symm
    · intro eq
      exact H.loopless e (eq.trans h)

/-- A vertex of a copy at `u` is `u` or the other end. -/
theorem eq_or_eq_otherEnd {u v : W} {e : F} (hu : H.Incident u e) (hv : H.Incident v e) :
    v = u ∨ v = H.otherEnd u e := by
  unfold otherEnd
  split_ifs with first
  · rcases hv with h | h
    · exact Or.inl (h.trans first)
    · exact Or.inr h
  · rcases hv with h | h
    · exact Or.inr h
    · rcases hu with h' | h'
      · exact (first h'.symm).elim
      · exact Or.inl (h.trans h'.symm)

theorem otherEnd_otherEnd {u : W} {e : F} (h : H.Incident u e) :
    H.otherEnd (H.otherEnd u e) e = u := by
  rcases H.eq_or_eq_otherEnd (H.otherEnd_incident u e) h with eq | eq
  · exact (H.otherEnd_ne h eq.symm).elim
  · exact eq.symm

/-- The other end of a copy at `u`, when the copy meets two distinct known vertices. -/
theorem otherEnd_eq {u v : W} {e : F} (hu : H.Incident u e) (hv : H.Incident v e)
    (ne : v ≠ u) : H.otherEnd u e = v :=
  ((H.eq_or_eq_otherEnd hu hv).resolve_left ne).symm

theorem joins_otherEnd {u : W} {e : F} (h : H.Incident u e) :
    H.Joins u (H.otherEnd u e) e := by
  unfold otherEnd
  split_ifs with first
  · exact Or.inl (Prod.ext first rfl)
  · rcases h with h | h
    · exact (first h.symm).elim
    · exact Or.inr (Prod.ext rfl h.symm)

/-- A vertex of degree one meets only one copy. -/
theorem eq_of_degree_one [Fintype F] {x : W} (one : H.degree x = 1) {e e' : F}
    (he : H.Incident x e) (he' : H.Incident x e') : e = e' := by
  have small : (H.incidentEdges x).card ≤ 1 := le_of_eq one
  exact Finset.card_le_one.mp small e (H.mem_incidentEdges.mpr he) e'
    (H.mem_incidentEdges.mpr he')

end Ends

section Links

variable {W F : Type*} [Fintype F] (H : Multigraph W F) {k : ℕ} (lab : W → Option (Fin k))

/-- The link `E_H(u,V_i)`: the copies at `u` whose other end has label `i`. -/
noncomputable def link (u : W) (i : Fin k) : Finset F :=
  (H.incidentEdges u).filter fun e => lab (H.otherEnd u e) = some i

theorem mem_link {u : W} {i : Fin k} {e : F} :
    e ∈ H.link lab u i ↔ H.Incident u e ∧ lab (H.otherEnd u e) = some i := by
  rw [link,mem_filter,mem_incidentEdges]

/-- A copy lies in the link `E_H(u,V_i)` exactly when it joins `u` to a vertex
with label `i`. -/
theorem mem_link_iff_joins {u : W} {i : Fin k} {e : F} :
    e ∈ H.link lab u i ↔ ∃ v, lab v = some i ∧ H.Joins u v e := by
  rw [mem_link]
  constructor
  · rintro ⟨inc,tag⟩
    exact ⟨H.otherEnd u e,tag,H.joins_otherEnd inc⟩
  · rintro ⟨v,tag,joins⟩
    have ends : H.Incident u e ∧ H.Incident v e ∧ v ≠ u := by
      rcases joins with h | h
      · have e1 : (H.ends e).1 = u := congrArg Prod.fst h
        have e2 : (H.ends e).2 = v := congrArg Prod.snd h
        refine ⟨Or.inl e1.symm,Or.inr e2.symm,fun eq => ?_⟩
        exact H.loopless e (e1.trans (e2.trans eq).symm)
      · have e1 : (H.ends e).1 = v := congrArg Prod.fst h
        have e2 : (H.ends e).2 = u := congrArg Prod.snd h
        refine ⟨Or.inr e2.symm,Or.inl e1.symm,fun eq => ?_⟩
        exact H.loopless e ((e1.trans eq).trans e2.symm)
    rw [H.otherEnd_eq ends.1 ends.2.1 ends.2.2]
    exact ⟨ends.1,tag⟩

/-- The degrees in a set of vertices count, for every copy, its ends in the set. -/
theorem sum_degree_eq_sum_card (S : Finset W) :
    ∑ w ∈ S, H.degree w = ∑ e : F, (S.filter fun w => H.Incident w e).card := by
  calc
    ∑ w ∈ S, H.degree w = ∑ w ∈ S, ∑ e : F, if H.Incident w e then 1 else 0 := by
      simp [degree,incidentEdges]
    _ = ∑ e : F, ∑ w ∈ S, if H.Incident w e then 1 else 0 := sum_comm
    _ = ∑ e : F, (S.filter fun w => H.Incident w e).card := by
      simp only [card_filter]

/-- The copies at `u` whose other end lies in the exceptional set. -/
noncomputable def exceptionalCopies (u : W) : Finset F :=
  (H.incidentEdges u).filter fun e => lab (H.otherEnd u e) = none

theorem mem_exceptionalCopies {u : W} {e : F} :
    e ∈ H.exceptionalCopies lab u ↔ H.Incident u e ∧ lab (H.otherEnd u e) = none := by
  rw [exceptionalCopies,mem_filter,mem_incidentEdges]

/-- The proportion `a_i(u)` of the link `E_H(u,V_i)`: the link has `a_i(u) Δ` copies. -/
noncomputable def linkWeight (D : ℕ) (u : W) (i : Fin k) : ℝ :=
  ((H.link lab u i).card : ℝ) / D

/-- A link is large if it has at least `8aΔ` copies. -/
abbrev LargeLink (a : ℝ) (D : ℕ) (u : W) (i : Fin k) : Prop :=
  8 * a * D ≤ ((H.link lab u i).card : ℝ)

/-- The copies at `u` outside the large links. -/
noncomputable def outsideLarge (a : ℝ) (D : ℕ) (u : W) : Finset F :=
  (H.incidentEdges u).filter fun e =>
    ¬ ∃ i, lab (H.otherEnd u e) = some i ∧ H.LargeLink lab a D u i

theorem mem_outsideLarge {a : ℝ} {D : ℕ} {u : W} {e : F} :
    e ∈ H.outsideLarge lab a D u ↔ H.Incident u e ∧
      ¬ ∃ i, lab (H.otherEnd u e) = some i ∧ H.LargeLink lab a D u i := by
  rw [outsideLarge,mem_filter,mem_incidentEdges]

/-- The private ends of the detached graph: the end outside the exceptional
set of every copy of a large link has degree one. -/
def PrivateEnds (a : ℝ) (D : ℕ) : Prop :=
  ∀ u i, lab u = none → H.LargeLink lab a D u i →
    ∀ e ∈ H.link lab u i, H.degree (H.otherEnd u e) = 1

/-- The summand of inequality (4.2) at the vertex `u`. -/
noncomputable def switchSurplus (a : ℝ) (D : ℕ) (i j : Fin k) (u : W) : ℝ :=
  max (H.linkWeight lab D u i * H.linkWeight lab D u j - 100 * a) 0

theorem switchSurplus_comm (a : ℝ) (D : ℕ) (i j : Fin k) (u : W) :
    H.switchSurplus lab a D i j u = H.switchSurplus lab a D j i u := by
  unfold switchSurplus
  rw [mul_comm (H.linkWeight lab D u i)]

theorem switchSurplus_nonneg (a : ℝ) (D : ℕ) (i j : Fin k) (u : W) :
    0 ≤ H.switchSurplus lab a D i j u :=
  le_max_right _ _

/-- The auxiliary graph `Q₀` on the labels: `i` and `j` are joined when
inequality (4.2) holds (TeX lines 2082–2086). -/
noncomputable def switchGraph [Fintype W] (a : ℝ) (D : ℕ) : SimpleGraph (Fin k) where
  Adj i j := i ≠ j ∧ 4 * (k : ℝ)^2 <
    ∑ u ∈ univ.filter (fun u => lab u = none), H.switchSurplus lab a D i j u
  symm := ⟨fun i j h => ⟨h.1.symm,by
    rw [sum_congr rfl fun u _ => H.switchSurplus_comm lab a D j i u]
    exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem switchGraph_adj [Fintype W] {a : ℝ} {D : ℕ} {i j : Fin k} :
    (H.switchGraph lab a D).Adj i j ↔ i ≠ j ∧ 4 * (k : ℝ)^2 <
      ∑ u ∈ univ.filter (fun u => lab u = none), H.switchSurplus lab a D i j u :=
  Iff.rfl

theorem card_link_le_degree (u : W) (i : Fin k) : (H.link lab u i).card ≤ H.degree u :=
  card_le_card (filter_subset _ _)

theorem linkWeight_nonneg (D : ℕ) (u : W) (i : Fin k) : 0 ≤ H.linkWeight lab D u i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem linkWeight_mul {D : ℕ} (pos : 0 < D) (u : W) (i : Fin k) :
    H.linkWeight lab D u i * D = (H.link lab u i).card :=
  div_mul_cancel₀ _ (by exact_mod_cast pos.ne')

/-- "Each link proportion is at most one" (TeX line 2094). -/
theorem linkWeight_le_one {D : ℕ} (pos : 0 < D) {u : W} (deg : H.degree u = D) (i : Fin k) :
    H.linkWeight lab D u i ≤ 1 := by
  have bound : ((H.link lab u i).card : ℝ) ≤ D := by
    exact_mod_cast deg ▸ H.card_link_le_degree lab u i
  exact (div_le_one (by exact_mod_cast pos)).mpr bound

/-- "First fix `u` with `a_i(u) a_j(u) > 100a`. Each link proportion is at most
one, so both `a_i(u)`, `a_j(u)` exceed `100a > 8a`" (TeX lines 2094–2096): the
link to `i` is large. -/
theorem largeLink_of_product {a : ℝ} {D : ℕ} (pos : 0 < D) (nonneg : 0 ≤ a) {u : W}
    (deg : H.degree u = D) {i j : Fin k}
    (big : 100 * a < H.linkWeight lab D u i * H.linkWeight lab D u j) :
    H.LargeLink lab a D u i := by
  have hi := H.linkWeight_nonneg lab D u i
  have hj := H.linkWeight_le_one lab pos deg j
  have prod := mul_le_mul_of_nonneg_left hj hi
  have Dpos : (0:ℝ) < D := by exact_mod_cast pos
  have weight : 8 * a ≤ H.linkWeight lab D u i := by linarith
  have scaled := mul_le_mul_of_nonneg_right weight Dpos.le
  rw [H.linkWeight_mul lab pos u i] at scaled
  exact scaled

/-- The copies at a vertex are those to the exceptional set and those of the links. -/
theorem degree_eq_exceptional_add_links (u : W) :
    H.degree u = (H.exceptionalCopies lab u).card + ∑ i, (H.link lab u i).card := by
  have split := card_eq_sum_card_fiberwise (f := fun e => lab (H.otherEnd u e))
    (s := H.incidentEdges u) (t := (univ : Finset (Option (Fin k)))) (fun _ _ => mem_univ _)
  rw [Fintype.sum_option] at split
  exact split

/-- "At most `r|U|` edges go to `U`" (TeX lines 2078–2079). -/
theorem card_exceptionalCopies_le [Fintype W] {r : ℕ} (mult : H.MultiplicityLE r) (u : W) :
    (H.exceptionalCopies lab u).card ≤ r * (univ.filter fun v => lab v = none).card := by
  have split := card_eq_sum_card_fiberwise (f := fun e => H.otherEnd u e)
    (s := H.exceptionalCopies lab u) (t := univ.filter fun v => lab v = none)
    (fun e he => mem_filter.mpr ⟨mem_univ _,((H.mem_exceptionalCopies lab).mp he).2⟩)
  have fiber (v : W) :
      ((H.exceptionalCopies lab u).filter fun e => H.otherEnd u e = v).card ≤ r := by
    refine (card_le_card ?_).trans (mult u v)
    intro e he
    obtain ⟨member,rfl⟩ := mem_filter.mp he
    have inc := ((H.mem_exceptionalCopies lab).mp member).1
    simp only [parallelEdges,mem_filter,mem_univ,true_and]
    exact H.joins_otherEnd inc
  rw [split]
  calc
    _ ≤ ∑ _v ∈ univ.filter (fun v => lab v = none), r := sum_le_sum fun v _ => fiber v
    _ = r * (univ.filter fun v => lab v = none).card := by
      rw [sum_const,smul_eq_mul,Nat.mul_comm]

/-- "At a vertex `u ∈ U`, the at most `k` small links together have fewer than
`8kaΔ` edges, and at most `r|U|` edges go to `U`. Thus the number outside the
large links is at most `8kaΔ + r|U| ≤ (8·5+1)aΔ = 41aΔ`" (TeX lines 2077–2080). -/
theorem card_outsideLarge_le [Fintype W] {r : ℕ} {a : ℝ} {D : ℕ} (mult : H.MultiplicityLE r)
    (small : (r : ℝ) * (univ.filter fun v => lab v = none).card ≤ a * D) (hk : k ≤ 5)
    (nonneg : 0 ≤ a * D) (u : W) : ((H.outsideLarge lab a D u).card : ℝ) ≤ 41 * a * D := by
  obtain ⟨smallLabels,hs⟩ : ∃ S : Finset (Fin k),
      S = univ.filter fun i => ¬ H.LargeLink lab a D u i := ⟨_,rfl⟩
  have cover : H.outsideLarge lab a D u ⊆
      H.exceptionalCopies lab u ∪ smallLabels.biUnion (H.link lab u) := by
    intro e he
    obtain ⟨inc,outside⟩ := (H.mem_outsideLarge lab).mp he
    cases tag : lab (H.otherEnd u e) with
    | none => exact mem_union_left _ ((H.mem_exceptionalCopies lab).mpr ⟨inc,tag⟩)
    | some i =>
      refine mem_union_right _ (mem_biUnion.mpr ⟨i,?_,(H.mem_link lab).mpr ⟨inc,tag⟩⟩)
      rw [hs]
      exact mem_filter.mpr ⟨mem_univ _,fun large => outside ⟨i,tag,large⟩⟩
  have total := (card_le_card cover).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have bound : ((H.outsideLarge lab a D u).card : ℝ) ≤
      (H.exceptionalCopies lab u).card + ∑ i ∈ smallLabels, ((H.link lab u i).card : ℝ) := by
    exact_mod_cast total
  have each : ∑ i ∈ smallLabels, ((H.link lab u i).card : ℝ) ≤
      ∑ _i ∈ smallLabels, 8 * a * D := by
    apply sum_le_sum
    intro i hi
    rw [hs] at hi
    exact le_of_lt (not_le.mp (mem_filter.mp hi).2)
  rw [sum_const,nsmul_eq_mul] at each
  have size : (smallLabels.card : ℝ) ≤ 5 := by
    have le : smallLabels.card ≤ k := by simpa using card_le_univ smallLabels
    exact_mod_cast le.trans hk
  have toU : ((H.exceptionalCopies lab u).card : ℝ) ≤ a * D := by
    have h := H.card_exceptionalCopies_le lab mult u
    have cast : ((H.exceptionalCopies lab u).card : ℝ) ≤
        (r : ℝ) * (univ.filter fun v => lab v = none).card := by exact_mod_cast h
    exact cast.trans small
  have scaled := mul_le_mul_of_nonneg_right size (by linarith : (0:ℝ) ≤ 8 * a * D)
  linarith

end Links

end Multigraph

end Overfull.V64
