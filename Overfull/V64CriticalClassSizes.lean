import Overfull.V64CriticalDeletionClasses

/-! In a feasible critical graph with a tight full vertex set, a deletion
coloring has exactly one class missing three vertices. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E)

theorem deletion_class_sizes_of_tight {d : ℕ} (full : G.Tight d univ) (e : E)
    {c : ((univ : Finset E).erase e) → Fin d} (hc : (G.onEdges (univ.erase e)).Proper c) :
    ∃ b : Fin d, (G.uncoveredBy (deletionClass e c b)).card = 3 ∧
      ∀ a ≠ b, (G.uncoveredBy (deletionClass e c a)).card = 1 := by
  let J := G.onEdges (univ.erase e)
  let m (i : Fin d) := (J.colorClassEdges c univ i).card
  let gap (i : Fin d) := G.order/2 - m i
  have cap (i : Fin d) : m i ≤ G.order/2 := by
    simpa only [m,order,card_univ] using J.card_colorClassEdges_le hc univ i
  have count := full.2
  rw [G.inducedEdgeCount_univ,card_univ] at count
  obtain ⟨k,hk⟩ := full.1
  change G.order = 2*k+1 at hk
  have half : G.order/2 = k := by omega
  have order1 : Fintype.card V-1 = 2*k := by change G.order-1 = _; omega
  rw [order1, Nat.mul_left_comm d 2] at count
  have edges : Fintype.card E = d*k := by omega
  have total : ∑ i, gap i = 1 := by
    unfold gap
    rw [sum_tsub_distrib _ (fun i _ => cap i),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
    change d*(G.order/2)-(∑ i, (J.colorClassEdges c univ i).card) = 1
    rw [← J.inducedEdgeCount_eq_sum,J.inducedEdgeCount_univ,Fintype.card_coe,
      card_erase_of_mem (mem_univ _),card_univ,half,← edges]
    have pos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e⟩
    omega
  obtain ⟨b,hb⟩ : ∃ b, 0 < gap b := by
    by_contra! h
    have zero := sum_eq_zero fun i (_ : i ∈ (univ : Finset (Fin d))) => Nat.eq_zero_of_le_zero (h i)
    omega
  have erase := sum_erase_add univ gap (mem_univ b)
  rw [total] at erase
  have rest : ∑ i ∈ univ.erase b, gap i = 0 := by omega
  have missed (i : Fin d) : (G.uncoveredBy (deletionClass e c i)).card = 2*gap i+1 := by
    rw [G.uncovered_deletionClass,card_sdiff_of_subset (J.coveredVertices_subset c univ i),
      J.card_coveredVertices hc,card_univ]
    change G.order-m i*2 = 2*(G.order/2-m i)+1
    have := cap i
    omega
  refine ⟨b,by rw [missed]; omega,?_⟩
  intro i ne
  have small := single_le_sum (f := gap) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,mem_univ _⟩)
  rw [rest] at small
  rw [missed]
  omega

end Overfull.V64.Multigraph
