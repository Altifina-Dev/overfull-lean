import Overfull.V69CoverDecision
import Overfull.V69CoverMatrix

/-! Polynomial enumeration of the support matchings at a bounded cover.
The candidate list uses at most s pairs per matching. -/

namespace Overfull.V69.Cover

open Finset Overfull.V64

def candidateRows (n s : ℕ) :=
  (List.range (s+1)).flatMap (fun j => ((BoundedOrder.pairs n).dedup.sublistsLen j).map List.toFinset)

def rowsFor {n : ℕ} (μ : Pair n → ℕ) (s : ℕ) := (candidateRows n s).filter (BoundedOrder.valid μ)

theorem candidateRows_size (n s : ℕ) : (candidateRows n s).length =
    ((List.range (s+1)).map (fun j => (BoundedOrder.pairs n).dedup.length.choose j)).sum := by
  simp [candidateRows,List.length_flatMap,List.length_sublistsLen]

theorem candidateRows_complete {n s : ℕ} {M : Row n} (small : M.card ≤ s) :
    M ∈ candidateRows n s := by
  let L := (BoundedOrder.pairs n).dedup.filter (fun p => decide (p ∈ M))
  have same : L.toFinset = M := by ext; simp [L,BoundedOrder.mem_pairs]
  have len : L.length = M.card := by
    rw [←List.toFinset_card_of_nodup ((List.nodup_dedup _).filter _),same]
  apply List.mem_flatMap.mpr
  refine ⟨L.length,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨L,?_,same⟩⟩
  exact List.mem_sublistsLen.mpr ⟨List.filter_sublist ..,rfl⟩

theorem matching_of_listed {n : ℕ} {μ : Pair n → ℕ} {s : ℕ} {M : Row n}
    (mem : M ∈ rowsFor μ s) : matching M := by
  exact (of_decide_eq_true (List.mem_filter.mp mem).2).2

open scoped Classical

variable {n : ℕ} {E : Type*} [Fintype E] {G : Multigraph (Fin n) E}

private theorem short_matching (S : Finset (Fin n)) (cover : VertexCover G S)
    {M : Row n} (h : G.SupportMatching M) : M.card ≤ S.card := by
  have pick (p : M) : ∃ v, v ∈ S ∧ v ∈ p.val := by
    obtain ⟨e,he⟩ := h.1 p.val p.property
    rw [←G.mem_bundle_iff.mp he]
    rcases cover e with ha | hb
    · exact ⟨_,ha,G.incident_iff_mem_unorderedEnds.mp (Or.inl rfl)⟩
    · exact ⟨_,hb,G.incident_iff_mem_unorderedEnds.mp (Or.inr rfl)⟩
  choose v inS inPair using pick
  let code (p : M) : S := ⟨v p,inS p⟩
  have inj : Function.Injective code := by
    intro p q eq
    have same : v p = v q := congrArg Subtype.val eq
    exact Subtype.ext (h.2 p.property q.property (v p) (inPair p) (same ▸ inPair q))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective code inj

theorem listed_of_supported (μ : Pair n → ℕ) (weights : ∀ p, μ p = (G.bundle p).card)
    (S : Finset (Fin n)) (cover : VertexCover G S) {M : Row n} (h : G.SupportMatching M) :
    M ∈ rowsFor μ S.card := by
  apply List.mem_filter.mpr
  refine ⟨candidateRows_complete (short_matching S cover h),?_⟩
  exact decide_eq_true ⟨fun p hp => (weights p).symm ▸ card_pos.mpr (h.1 p hp),
    fun _ hp _ hq => h.2 hp hq⟩

end Overfull.V69.Cover
