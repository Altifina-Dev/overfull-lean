import Overfull.V64OutsideAttachments

/-! Realize prescribed demands at the neighbors of z by distinct labeled
edges of the Petersen obstruction before applying Lemma 11.1. -/

namespace Overfull.V64.OutsideAttachments

open Finset
open scoped Classical

theorem neighbor_demands {E : Type*} [Fintype E] {R : Multigraph PetersenVertex E} {D r s : ℕ}
    (petersen : PetersenObstruction R D) (hr : 0 < r) (large : 6*r < D) (rs : r ≤ s)
    {S : Finset PetersenVertex} (five : S.card = 5) {z : PetersenVertex} (away : z ∉ S)
    (cap : ∀ u ∈ S, ∀ v ∈ S, R.multiplicity u v ≤ r)
    (g : PetersenVertex → ℕ) (fits : ∀ v, g v ≤ R.multiplicity z v) (limited : ∀ v ∈ S, g v ≤ s) :
    ∑ v, g v ≤ min D (2*s+2*r-1) := by
  classical
  choose pieces used size using fun v => exists_subset_card_eq (show g v ≤ (R.parallelEdges z v).card from fits v)
  let F := univ.biUnion pieces
  have pairUnique {a b : PetersenVertex} {e : E} (ea : e ∈ R.parallelEdges z a)
      (eb : e ∈ R.parallelEdges z b) : a = b := by
    rcases (show R.Joins z a e from (mem_filter.mp ea).2) with h | h <;>
      rcases (show R.Joins z b e from (mem_filter.mp eb).2) with k | k <;> rw [h] at k <;>
      simp only [Prod.mk.injEq] at k <;> grind
  have apart (a b : PetersenVertex) (ne : a ≠ b) : Disjoint (pieces a) (pieces b) :=
    disjoint_left.mpr (fun _ ea eb => ne (pairUnique (used a ea) (used b eb)))
  have total : F.card = ∑ v, g v := by rw [card_biUnion (fun a _ b _ => apart a b)]; simp only [size]
  rw [← total]
  apply outside_attachments hr large rs petersen.2.2.1 petersen.2.1 petersen.1
    (fun h => petersen.not_colorable ⟨h.choose,h.choose_spec.1⟩) S five z away cap
  · intro e he
    obtain ⟨v,_,hit⟩ := mem_biUnion.mp he
    rcases (show R.Joins z v e from (mem_filter.mp (used v hit)).2) with h | h <;>
      apply R.mem_incidentEdges.mpr <;> simp [Multigraph.Incident,h]
  · intro v hv
    have eq : F ∩ R.parallelEdges z v = pieces v := by
      ext e
      constructor
      · intro he
        obtain ⟨j,_,hj⟩ := mem_biUnion.mp (mem_inter.mp he).1
        exact (pairUnique (used j hj) (mem_inter.mp he).2) ▸ hj
      · intro he
        exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨v,mem_univ _,he⟩,used v he⟩
    rw [eq,size]
    exact limited _ hv

end Overfull.V64.OutsideAttachments
