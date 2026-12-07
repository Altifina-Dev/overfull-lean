import Overfull.V69CoverWitness
import Overfull.V69BoundedOrder
import Overfull.V64SharpDeletionCounts
import Overfull.V64SheetDegrees

/-! The small-witness decision test in Lemma 13.4. Generate the
subsets of each bounded size directly and test their binary multiplicities. -/

namespace Overfull.V69.Cover

open Finset Overfull.V64
open scoped Classical

def shortLists (n k : ℕ) : List (List (Fin n)) :=
  (List.range (k+1)).flatMap (fun j => (List.finRange n).sublistsLen j)

theorem mem_shortLists {n k : ℕ} (L : List (Fin n)) :
    L ∈ shortLists n k ↔ L.Sublist (List.finRange n) ∧ L.length ≤ k := by
  simp [shortLists,List.mem_sublistsLen, and_comm]

theorem number_of_tests (n k : ℕ) : (shortLists n k).length =
    ((List.range (k+1)).map (fun j => n.choose j)).sum := by
  simp [shortLists,List.length_flatMap,List.length_sublistsLen]

def restrictWeights {n : ℕ} (μ : Sym2 (Fin n) → ℕ) (L : List (Fin n)) :
    Sym2 (Fin L.length) → ℕ := fun p => μ (Sym2.map L.get p)

def witness? {n : ℕ} (μ : Sym2 (Fin n) → ℕ) (D s : ℕ) : Option (List (Fin n)) :=
  (shortLists n (3*s-1)).find? (fun L => (BoundedOrder.color (restrictWeights μ L) D).isNone)

def degreesFit {n : ℕ} (μ : Sym2 (Fin n) → ℕ) (D : ℕ) : Bool :=
  decide (∀ u, ∑ v, μ s(u,v) ≤ D)

def feasible {n : ℕ} (μ : Sym2 (Fin n) → ℕ) (D s : ℕ) : Bool :=
  degreesFit μ D && (witness? μ D s).isNone

variable {n : ℕ} {E : Type*} [Fintype E] (G : Multigraph (Fin n) E)
variable (μ : Sym2 (Fin n) → ℕ) (weights : ∀ p, μ p = (G.bundle p).card)

private noncomputable def shoreLabels (L : List (Fin n)) (nodup : L.Nodup) :
    Fin L.length ≃ ↥L.toFinset := by
  let f (i : Fin L.length) : L.toFinset := ⟨L.get i,List.mem_toFinset.mpr (List.get_mem ..)⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j eq
    exact nodup.get_inj_iff.mp (congrArg Subtype.val eq)
  · intro v
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp v.property)
    exact ⟨i,Subtype.ext eq⟩

include weights in
private theorem decision_on_list (L : List (Fin n)) (nodup : L.Nodup) (D : ℕ) :
    (BoundedOrder.color (restrictWeights μ L) D).isSome ↔ (G.inducedOn L.toFinset).Colorable D := by
  let J := G.inducedOn L.toFinset
  let i := shoreLabels L nodup
  let j := Equiv.refl ↥(G.inducedEdges L.toFinset)
  let K := J.reindex i.symm j
  have indexed : ∀ p, restrictWeights μ L p = (K.bundle p).card := by
    intro p
    induction p using Sym2.inductionOn with
    | _ u v =>
      change μ s(L.get u,L.get v) = (K.bundle s(u,v)).card
      rw [weights,G.bundle_mk,K.bundle_mk]
      change G.multiplicity (L.get u) (L.get v) = K.multiplicity u v
      have m := J.reindex_multiplicity i.symm j (i u) (i v)
      simp only [Equiv.symm_apply_apply] at m
      exact ((G.multiplicity_inducedOn L.toFinset (i u) (i v)).symm.trans m.symm)
  exact (BoundedOrder.color_isSome_iff _ K indexed D).trans (J.reindex_colorable ..)

include weights in
theorem returns_witness {D s : ℕ} {L : List (Fin n)} (found : witness? μ D s = some L) :
    L.toFinset.card ≤ 3*s-1 ∧ ¬(G.inducedOn L.toFinset).Colorable D := by
  have member := (mem_shortLists L).mp (List.mem_of_find?_eq_some found)
  have rejected := (List.find?_eq_some_iff_append.mp found).1
  refine ⟨(List.toFinset_card_le L).trans member.2,?_⟩
  intro allowed
  have success := (decision_on_list G μ weights L
    ((List.nodup_finRange n).sublist member.1) D).mpr allowed
  simp_all

include weights in
theorem feasible_iff (S : Finset (Fin n)) (cover : VertexCover G S) (D : ℕ) :
    feasible μ D S.card ↔ G.Colorable D := by
  have row (v : Fin n) : ∑ u, μ s(v,u) = G.degree v := by
    simpa [weights,G.bundle_mk,Multigraph.multiplicity] using
      Overfull.V64.WeightedPartition.sum_multiplicity G v
  have degreeOK : degreesFit μ D ↔ ∀ v, G.degree v ≤ D := by simp [degreesFit,row]
  simp only [feasible,Bool.and_eq_true,degreeOK,Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨bounds,none⟩
    by_contra bad
    obtain ⟨U,small,fail⟩ := bounded_cover_witness G S cover bounds bad
    let L := (List.finRange n).filter (fun v => decide (v ∈ U))
    have same : L.toFinset = U := by ext v; simp [L]
    have nodup : L.Nodup := (List.nodup_finRange n).filter _
    have member : L ∈ shortLists n (3*S.card-1) := (mem_shortLists L).mpr
      ⟨List.filter_sublist ..,by rw [←List.toFinset_card_of_nodup nodup,same]; exact small⟩
    have test := (List.find?_eq_none.mp none) L member
    have h := (decision_on_list G μ weights L nodup D).mp (by
      cases eq : BoundedOrder.color (restrictWeights μ L) D <;> simp_all)
    exact fail (same ▸ h)
  · intro color
    refine ⟨G.degree_le_of_colorable color,?_⟩
    cases h : witness? μ D S.card with
    | none => rfl
    | some L => exact ((returns_witness G μ weights h).2 (G.colorable_inducedOn color _)).elim

end Overfull.V69.Cover
