import Overfull.V64Multigraph
import Mathlib.Logic.Equiv.Fin.Basic

/-! Replication of labeled edges and indexed matching covers in the
matching-scaling theorem. An edge occurring in `t` indexed matchings
corresponds to `t` distinct, individually colored edge copies. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} (G : Overfull.V64.Multigraph V E)

def parallelCopies (t : ℕ) : Overfull.V64.Multigraph V (E × Fin t) where
  ends x := G.ends x.1
  loopless x := G.loopless x.1

private theorem parallel_count [Fintype E] (t : ℕ) (p : E → Prop) :
    ((univ : Finset (E × Fin t)).filter fun e => p e.1).card =
      t * ((univ : Finset E).filter p).card := by
  have sets : ((univ : Finset (E × Fin t)).filter fun e => p e.1) =
      (univ.filter p ×ˢ (univ : Finset (Fin t))) := by
    ext a
    simp
  rw [sets, card_product, card_univ, Fintype.card_fin, Nat.mul_comm]

@[simp] theorem degree_parallelCopies [Fintype E] (t : ℕ) (v : V) :
    (G.parallelCopies t).degree v = t * G.degree v :=
  parallel_count t (G.Incident v)

@[simp] theorem multiplicity_parallelCopies [Fintype E] (t : ℕ) (u v : V) :
    (G.parallelCopies t).multiplicity u v = t * G.multiplicity u v :=
  parallel_count t (G.Joins u v)

@[simp] theorem inducedEdgeCount_parallelCopies [Fintype E] (t : ℕ) (X : Finset V) :
    (G.parallelCopies t).inducedEdgeCount X = t * G.inducedEdgeCount X := by
  have sets : (G.parallelCopies t).inducedEdges X = G.inducedEdges X ×ˢ (univ : Finset (Fin t)) := by
    ext e
    simp [parallelCopies]
  rw [inducedEdgeCount, sets, card_product, card_univ, Fintype.card_fin, Nat.mul_comm]
  rfl

@[simp] theorem maxDegree_parallelCopies [Fintype V] [Fintype E] (t : ℕ) :
    (G.parallelCopies t).maxDegree = t * G.maxDegree := by
  have eq : (G.parallelCopies t).degree = fun v => t * G.degree v :=
    funext (G.degree_parallelCopies t)
  rw [maxDegree, eq, maxDegree]
  exact (apply_sup_eq_sup_comp_of_linearOrder (fun n => t*n) (fun _ _ h => Nat.mul_le_mul_left t h)
    (Nat.mul_zero t)).symm

theorem tight_parallelCopies [Fintype E] {d : ℕ} (t : ℕ) {X : Finset V}
    (tight : 2 * G.inducedEdgeCount X = d * (X.card - 1)) :
    2 * (G.parallelCopies t).inducedEdgeCount X = (t*d) * (X.card - 1) := by
  rw [inducedEdgeCount_parallelCopies]
  calc
    2 * (t * G.inducedEdgeCount X) = t * (2 * G.inducedEdgeCount X) := by ac_rfl
    _ = _ := by rw [tight, Nat.mul_assoc]

theorem feasible_parallelCopies [Fintype E] {d : ℕ} (t : ℕ) (hf : G.Feasible d) :
    (G.parallelCopies t).Feasible (t*d) := by
  refine ⟨fun v => (G.degree_parallelCopies t v).le.trans (Nat.mul_le_mul_left _ (hf.1 v)), ?_⟩
  intro X odd
  calc
    2 * (G.parallelCopies t).inducedEdgeCount X = t * (2 * G.inducedEdgeCount X) := by
      rw [inducedEdgeCount_parallelCopies]
      ac_rfl
    _ ≤ t * (d * (X.card - 1)) := Nat.mul_le_mul_left _ (hf.2 X odd)
    _ = _ := (Nat.mul_assoc ..).symm

/-- Give each layer a disjoint copy of the palette. -/
theorem colorable_parallelCopies {d : ℕ} (t : ℕ) (h : G.Colorable d) :
    (G.parallelCopies t).Colorable (t*d) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun a => finProdFinEquiv (a.2, c a.1), ?_⟩
  intro v e f he hf same
  have pair := finProdFinEquiv.injective same
  exact Prod.ext (hc he hf (congrArg Prod.snd pair)) (congrArg Prod.fst pair)

/-- Repeat an existing coloring of a replicated graph with disjoint palettes. -/
theorem colorable_mul_parallelCopies {t d : ℕ} (s : ℕ) (h : (G.parallelCopies t).Colorable d) :
    (G.parallelCopies (s*t)).Colorable (s*d) := by
  obtain ⟨c, hc⟩ := h
  let split : Fin (s*t) ≃ Fin s × Fin t := finProdFinEquiv.symm
  refine ⟨fun e => finProdFinEquiv ((split e.2).1,c (e.1,(split e.2).2)), ?_⟩
  intro v e f he hf same
  have pair := finProdFinEquiv.injective same
  have inner := @hc v (e.1,(split e.2).2) (f.1,(split f.2).2) he hf (congrArg Prod.snd pair)
  exact Prod.ext (congrArg (Prod.fst : E × Fin t → E) inner)
    (split.injective (Prod.ext (congrArg (Prod.fst : Fin s × Fin d → Fin s) pair)
      (congrArg (Prod.snd : E × Fin t → Fin t) inner)))

/-- A set of original labels is a matching, including when several original
labels lie on the same pair of endpoints. -/
def IsMatching (M : Finset E) : Prop :=
  ∀ ⦃v e f⦄, e ∈ M → f ∈ M → G.Incident v e → G.Incident v f → e = f

def IsPerfectMatching (M : Finset E) : Prop :=
  G.IsMatching M ∧ ∀ v, ∃ e ∈ M, G.Incident v e

/-- Different indices may carry identical matchings. -/
def MatchingCover (t d : ℕ) : Prop :=
  ∃ M : Fin d → Finset E, (∀ i, G.IsMatching (M i)) ∧
    ∀ e, (univ.filter fun i => e ∈ M i).card = t

def PerfectMatchingCover (t d : ℕ) : Prop :=
  ∃ M : Fin d → Finset E, (∀ i, G.IsPerfectMatching (M i)) ∧
    ∀ e, (univ.filter fun i => e ∈ M i).card = t

private noncomputable def projectedClass [Fintype E] {t d : ℕ}
    (c : E × Fin t → Fin d) (i : Fin d) : Finset E :=
  univ.filter fun e => ∃ j, c (e,j) = i

private theorem projectedClass_properties [Fintype E] {t d : ℕ}
    {c : E × Fin t → Fin d} (hc : (G.parallelCopies t).Proper c) :
    (∀ i, G.IsMatching (projectedClass c i)) ∧
      ∀ e, (univ.filter fun i => e ∈ projectedClass c i).card = t := by
  classical
  constructor
  · intro i v e f he hf ein fin
    obtain ⟨j, hj⟩ := (mem_filter.mp he).2
    obtain ⟨k, hk⟩ := (mem_filter.mp hf).2
    exact congrArg Prod.fst (@hc v (e,j) (f,k) ein fin (hj.trans hk.symm))
  · intro e
    let number (i : Fin t) := c (e,i)
    have inj : Function.Injective number := by
      intro i j h
      exact congrArg Prod.snd (@hc (G.ends e).1 (e,i) (e,j) (Or.inl rfl) (Or.inl rfl) h)
    have same : (univ.filter fun i => e ∈ projectedClass c i) = univ.image number := by
      apply Finset.ext
      intro i
      simp [projectedClass, number]
    rw [same, card_image_of_injective _ inj, card_univ, Fintype.card_fin]

theorem matchingCover_iff_parallelCopies_colorable [Fintype E] {t d : ℕ} :
    G.MatchingCover t d ↔ (G.parallelCopies t).Colorable d := by
  classical
  constructor
  · rintro ⟨M, matching, count⟩
    let appearances (e : E) := univ.filter fun i => e ∈ M i
    let number (e : E) : Fin t ≃ appearances e := Fintype.equivOfCardEq (by
      simpa only [Fintype.card_fin, Fintype.card_coe] using (count e).symm)
    refine ⟨fun e => (number e.1 e.2).val, ?_⟩
    rintro v ⟨e,j⟩ ⟨f,k⟩ he hf same
    change (number e j).val = (number f k).val at same
    have eMember : e ∈ M (number e j).val := (mem_filter.mp (number e j).property).2
    have fMember : f ∈ M (number e j).val := same ▸ (mem_filter.mp (number f k).property).2
    have ef : e = f := matching _ eMember fMember he hf
    subst f
    exact Prod.ext rfl ((number e).injective (Subtype.ext same))
  · rintro ⟨c, hc⟩
    exact ⟨projectedClass c, G.projectedClass_properties hc⟩

theorem feasible_of_matchingCover [Fintype E] {t d : ℕ} (ht : 0 < t)
    (cover : G.MatchingCover t (t*d)) : G.Feasible d := by
  have color := G.matchingCover_iff_parallelCopies_colorable.mp cover
  constructor
  · intro v
    have bound := (G.parallelCopies t).degree_le_of_colorable color v
    rw [degree_parallelCopies] at bound
    exact Nat.le_of_mul_le_mul_left bound ht
  · intro X odd
    have bound := (G.parallelCopies t).noOverfull_of_colorable color X odd
    rw [inducedEdgeCount_parallelCopies, Nat.mul_left_comm 2 t, Nat.mul_assoc t] at bound
    exact Nat.le_of_mul_le_mul_left bound ht

theorem colorable_even_parallelCopies_of_double_cover [Fintype E] {t d : ℕ}
    (even : Even t) (cover : G.MatchingCover 2 (2*d)) : (G.parallelCopies t).Colorable (t*d) := by
  obtain ⟨s,hs⟩ := even
  have eq : t = s*2 := by omega
  rw [eq, Nat.mul_assoc]
  exact G.colorable_mul_parallelCopies s (G.matchingCover_iff_parallelCopies_colorable.mp cover)

theorem perfectMatchingCover_of_parallelCopies_factorization [Fintype E] {t d : ℕ}
    (h : (G.parallelCopies t).OneFactorization d) : G.PerfectMatchingCover t d := by
  classical
  obtain ⟨c, hc, hits⟩ := h
  obtain ⟨matching, count⟩ := G.projectedClass_properties hc
  refine ⟨projectedClass c, fun i => ⟨matching i, fun v => ?_⟩, count⟩
  obtain ⟨e, he, same⟩ := hits v i
  exact ⟨e.1, mem_filter.mpr ⟨mem_univ _, ⟨e.2,same⟩⟩, he⟩

theorem perfectMatchingCover_of_regular_matchingCover [Fintype E] {d t : ℕ}
    (reg : G.Regular d) (cover : G.MatchingCover t (t*d)) : G.PerfectMatchingCover t (t*d) := by
  have regular : (G.parallelCopies t).Regular (t*d) := fun v => by
    rw [degree_parallelCopies, reg v]
  exact G.perfectMatchingCover_of_parallelCopies_factorization
    (((G.parallelCopies t).colorable_iff_oneFactorization_of_regular regular).mp
      (G.matchingCover_iff_parallelCopies_colorable.mp cover))

theorem chromaticIndex_parallelCopies_of_classOne [Fintype V] [Fintype E] (t : ℕ)
    (one : G.chromaticIndex = G.maxDegree) : (G.parallelCopies t).chromaticIndex = t * G.maxDegree := by
  rw [← G.maxDegree_parallelCopies, (G.parallelCopies t).chromaticIndex_eq_maxDegree_iff,
    G.maxDegree_parallelCopies]
  exact G.colorable_parallelCopies t (G.chromaticIndex_eq_maxDegree_iff.mp one)

end Overfull.V64.Multigraph
