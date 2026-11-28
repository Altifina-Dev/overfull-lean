import Overfull.CriticalHighCharge
import Overfull.CriticalRowIdentity

/-! In Cao and Chen's intersection lemma the colour on the first
edge is omitted from each row. Restoring one entry per chosen row
increases the number of possible common colours by at most the
number of rows. -/
namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing CriticalDischarging

def DeletedRowBound : Prop :=
  ∀ e : ℝ, 0<e → e<1 → ∃ k t N : ℕ, 0<k ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    N≤G.maxDegree → Critical G → ∀ x y (c : PEC G (Fin G.maxDegree)), Hole c y x →
    e*G.maxDegree≤G.degree x → (G.degree x:ℝ)<(1-e)*G.maxDegree →
    let q := (1-e)*G.maxDegree
    ∀ z⊆selectedRows c q x y, z.card=k → ∀ u : Finset (Fin G.maxDegree),
      (∀ i∈z, u⊆otherBad c q x i) → u.card≤t

theorem intersections_from_deleted_rows (localBound : DeletedRowBound) : BoundedIntersections := by
  classical
  intro e ep e1
  obtain ⟨k,t,N,pos,bound⟩ := localBound e ep e1
  refine ⟨k-1,t+k+1,N,?_⟩
  intro V _ _ G _ large hc x y c hole dx low
  dsimp only
  intro z sub sz u szU allRows
  obtain ⟨s,ss,sk⟩ := exists_subset_card_eq (s:=z) (n:=k) (by omega)
  have selected (i : ↥s) : ∃ a, c.col x i.val=some a := by
    obtain ⟨_,a,_,col⟩ := mem_filter.mp (sub (ss i.property))
    exact ⟨a,col⟩
  choose tone edge using selected
  let reserved := univ.image tone
  have size : reserved.card≤k := by simpa [reserved,sk] using (card_image_le (f:=tone) (s:=univ))
  have small := bound V G large hc x y c hole dx low s (ss.trans sub) sk (u\reserved) (by
    intro i hi a ha
    obtain ⟨inU,out⟩ := mem_sdiff.mp ha
    refine mem_filter.mpr ⟨allRows i (ss hi) inU,?_⟩
    intro col
    have eq := Option.some.inj ((edge ⟨i,hi⟩).symm.trans col)
    exact out (mem_image.mpr ⟨⟨i,hi⟩,mem_univ _,eq⟩))
  have add := card_sdiff_add_card_inter u reserved
  have used : (u ∩ reserved).card≤k := (card_le_card inter_subset_right).trans size
  omega

end Overfull.CaoChen
