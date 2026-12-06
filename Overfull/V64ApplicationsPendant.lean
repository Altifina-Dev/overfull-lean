import Overfull.V64ApplicationsCritical
import Overfull.V64ApplicationsScaling

/-! Adding one pendant edge to an old vertex preserves a matching cover
whenever sufficiently many of its indexed matchings miss that vertex. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} (G : Overfull.V64.Multigraph V E) (x : V)

def addLeaf : Overfull.V64.Multigraph (Option V) (Option E) where
  ends
    | none => (some x,none)
    | some e => (some (G.ends e).1,some (G.ends e).2)
  loopless
    | none => Option.some_ne_none _
    | some e => fun h => G.loopless e (Option.some.inj h)

local notation "H" => G.addLeaf x

@[simp] theorem order_addLeaf [Fintype V] : (H).order = G.order + 1 := by
  simp [order]

@[simp] theorem incident_addLeaf_some (v : V) (e : E) :
    (H).Incident (some v) (some e) ↔ G.Incident v e := by simp [Incident,addLeaf]

@[simp] theorem incident_addLeaf_base (v : V) :
    (H).Incident (some v) none ↔ v = x := by simp [Incident,addLeaf]

@[simp] theorem incident_addLeaf_tip (e : Option E) :
    (H).Incident none e ↔ e = none := by cases e <;> simp [Incident,addLeaf]

private theorem count_option [Fintype E] (p : Option E → Prop) :
    (univ.filter p).card = (univ.filter fun e => p (some e)).card + if p none then 1 else 0 := by
  classical
  calc
    _ = ∑ e, if p e then 1 else 0 := by simp
    _ = _ := by rw [Fintype.sum_option]; simp [add_comm]

@[simp] theorem degree_addLeaf_some [Fintype E] (v : V) :
    (H).degree (some v) = G.degree v + if v = x then 1 else 0 := by
  simpa only [degree, incidentEdges, incident_addLeaf_some, incident_addLeaf_base] using
    count_option ((H).Incident (some v))

@[simp] theorem degree_addLeaf_none [Fintype E] : (H).degree none = 1 := by
  rw [degree,incidentEdges,count_option]
  simp

@[simp] theorem multiplicity_addLeaf_some [Fintype E] (u v : V) :
    (H).multiplicity (some u) (some v) = G.multiplicity u v := by
  unfold multiplicity parallelEdges
  rw [count_option]
  simp [Joins,addLeaf]
  congr 1
  ext e
  simp [Joins,Prod.ext_iff]

theorem multiplicityLE_addLeaf [Fintype E] {r : ℕ} (hr : 0 < r) (cap : G.MultiplicityLE r) :
    (H).MultiplicityLE r := by
  rintro (_ | u) (_ | v)
  · rw [multiplicity,parallelEdges,count_option]
    simp [Joins,addLeaf]
  · rw [multiplicity,parallelEdges,count_option]
    simp [Joins,addLeaf]
    split <;> omega
  · rw [multiplicity,parallelEdges,count_option]
    simp [Joins,addLeaf]
    split <;> omega
  · simpa only [multiplicity_addLeaf_some] using cap u v

theorem maxDegree_addLeaf [Fintype V] [Fintype E] (hx : G.degree x < G.maxDegree) :
    (H).maxDegree = G.maxDegree := by
  apply le_antisymm
  · apply Finset.sup_le
    rintro (_ | u) _
    · rw [degree_addLeaf_none]
      omega
    · rw [degree_addLeaf_some]
      split_ifs with h
      · subst u
        omega
      · simpa using G.degree_le_maxDegree u
  · apply Finset.sup_le
    intro u _
    have atU := (H).degree_le_maxDegree (some u)
    rw [degree_addLeaf_some] at atU
    omega

theorem colorable_of_addLeaf {k : ℕ} (h : (H).Colorable k) : G.Colorable k := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c ∘ some,?_⟩
  intro u e f he hf same
  exact Option.some.inj (hc ((G.incident_addLeaf_some x u e).mpr he)
    ((G.incident_addLeaf_some x u f).mpr hf) same)

theorem colorable_addLeaf [Fintype E] {k : ℕ} (h : G.Colorable k) (hx : G.degree x < k) :
    (H).Colorable k := by
  obtain ⟨c,hc⟩ := h
  let used := (G.incidentEdges x).image c
  have small : used.card < k := lt_of_le_of_lt card_image_le hx
  obtain ⟨i,hi⟩ : ∃ i : Fin k, i ∉ used := by
    by_contra! h
    have eq := eq_univ_iff_forall.mpr h
    simp [eq] at small
  have miss (e : E) (he : G.Incident x e) : c e ≠ i := fun same =>
    hi (mem_image.mpr ⟨e,G.mem_incidentEdges.mpr he,same⟩)
  let b : Option E → Fin k := fun e => e.elim i c
  refine ⟨b,?_⟩
  rintro (_ | u) e f he hf same
  · simp only [incident_addLeaf_tip] at he hf
    exact he.trans hf.symm
  · cases e with
    | none =>
      have ux := (G.incident_addLeaf_base x u).mp he
      subst u
      cases f with
      | none => rfl
      | some f => exact (miss f ((G.incident_addLeaf_some x x f).mp hf) same.symm).elim
    | some e =>
      cases f with
      | none =>
        have ux := (G.incident_addLeaf_base x u).mp hf
        subst u
        exact (miss e ((G.incident_addLeaf_some x x e).mp he) same).elim
      | some f => exact congrArg some (hc ((G.incident_addLeaf_some x u e).mp he)
          ((G.incident_addLeaf_some x u f).mp hf) same)

theorem connected_addLeaf [Fintype V] [Fintype E] (hG : G.Connected) : (H).Connected := by
  refine ⟨⟨none⟩,?_⟩
  intro A ne full
  let U := univ.filter fun v => some v ∈ A
  have mem (v : V) : v ∈ U ↔ some v ∈ A := by simp [U]
  by_cases occupied : U.Nonempty
  · by_cases all : U = univ
    · have old (u : V) : some u ∈ A := (mem u).mp (all ▸ mem_univ u)
      have no : none ∉ A := by
        intro yes
        exact full (eq_univ_iff_forall.mpr (by rintro (_ | u); exact yes; exact old u))
      exact ⟨none,⟨some x,old x,(G.incident_addLeaf_base x x).mpr rfl⟩,
        fun h => no (((H).mem_inducedEdges.mp h).2)⟩
    · obtain ⟨e,⟨u,hu,inc⟩,cross⟩ := hG.2 U occupied all
      refine ⟨some e,⟨some u,(mem u).mp hu,(G.incident_addLeaf_some x u e).mpr inc⟩,?_⟩
      intro inside
      have ends := (H).mem_inducedEdges.mp inside
      exact cross (G.mem_inducedEdges.mpr ⟨(mem _).mpr ends.1,(mem _).mpr ends.2⟩)
  · have no (u : V) : some u ∉ A := fun h => occupied ⟨u,(mem u).mpr h⟩
    have new : none ∈ A := by
      obtain ⟨_ | u,h⟩ := ne
      · exact h
      · exact (no u h).elim
    exact ⟨none,⟨none,new,(G.incident_addLeaf_tip x none).mpr rfl⟩,
      fun h => no x (((H).mem_inducedEdges.mp h).1)⟩

/-- Every indexed matching missing the attachment vertex can take the new
pendant edge. Old edge memberships remain fixed at every index. -/
theorem matchingCover_addLeaf [Fintype E] {t k : ℕ} (hG : G.MatchingCover t k)
    (room : G.degree x * t + t ≤ k) : (H).MatchingCover t k := by
  obtain ⟨M,matching,occurs⟩ := hG
  let uses (e : E) := univ.filter fun i => e ∈ M i
  let blocked := (G.incidentEdges x).biUnion uses
  have blockedSize : blocked.card ≤ G.degree x * t :=
    card_biUnion_le_card_mul _ _ t (fun e _ => (occurs e).le)
  have available : t ≤ blockedᶜ.card := by
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨I,free,size⟩ := exists_subset_card_eq available
  have miss (i : Fin k) (hi : i ∈ I) (e : E) (he : e ∈ M i) : ¬ G.Incident x e := by
    intro inc
    exact (mem_compl.mp (free hi)) (mem_biUnion.mpr
      ⟨e,G.mem_incidentEdges.mpr inc,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
  let N (i : Fin k) := (univ : Finset (Option E)).filter fun e =>
    match e with | none => i ∈ I | some f => f ∈ M i
  have tip (i : Fin k) : none ∈ N i ↔ i ∈ I := by simp [N]
  have old (i : Fin k) (e : E) : some e ∈ N i ↔ e ∈ M i := by simp [N]
  refine ⟨N,?_,?_⟩
  · rintro i (_ | u) e f he hf incE incF
    · exact ((G.incident_addLeaf_tip x e).mp incE).trans ((G.incident_addLeaf_tip x f).mp incF).symm
    · cases e with
      | none =>
        have ux := (G.incident_addLeaf_base x u).mp incE
        subst u
        cases f with
        | none => rfl
        | some f => exact (miss i ((tip i).mp he) f ((old i f).mp hf)
            ((G.incident_addLeaf_some x x f).mp incF)).elim
      | some e =>
        cases f with
        | none =>
          have ux := (G.incident_addLeaf_base x u).mp incF
          subst u
          exact (miss i ((tip i).mp hf) e ((old i e).mp he)
            ((G.incident_addLeaf_some x x e).mp incE)).elim
        | some f => exact congrArg some (matching i ((old i e).mp he) ((old i f).mp hf)
            ((G.incident_addLeaf_some x u e).mp incE) ((G.incident_addLeaf_some x u f).mp incF))
  · rintro (_ | e)
    · simpa only [tip,filter_mem_eq_inter,univ_inter] using size
    · simpa only [old] using occurs e

end Overfull.V64.Multigraph
