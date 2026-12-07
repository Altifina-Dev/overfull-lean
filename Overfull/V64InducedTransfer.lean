import Overfull.V64CompletionStatement

/-! Transfer of vertex sets, induced edge counts and tight sets from a
multigraph `K` to a multigraph `L` that is induced on a vertex set `Y` of
`K`. The induced copy is used through its vertex map and its edge map. -/

namespace Overfull.V64

open Finset
open scoped Classical

namespace Multigraph

variable {V E V' E' : Type*} [Fintype E'] {L : Multigraph V E} {K : Multigraph V' E'}
  {Y : Finset V'}

/-- An induced copy as a pair of injective maps: the vertices of `L` go onto
`Y`, the copies of `L` go onto the copies of `K` inside `Y`, and ends are
preserved. -/
theorem InducedAt.exists_maps (induced : L.InducedAt K Y) :
    ∃ (ι : V → V') (κ : E → E'), Function.Injective ι ∧ Function.Injective κ ∧
      (∀ v, ι v ∈ Y) ∧ (∀ y ∈ Y, ∃ v, ι v = y) ∧
      (∀ e, K.ends (κ e) = (ι (L.ends e).1,ι (L.ends e).2)) ∧
      ∀ f, (K.ends f).1 ∈ Y → (K.ends f).2 ∈ Y → ∃ e, κ e = f := by
  obtain ⟨i,j,eq⟩ := induced
  refine ⟨fun v => (i v).val,fun e => (j e).val,
    fun a b h => i.injective (Subtype.ext h),fun a b h => j.injective (Subtype.ext h),
    fun v => (i v).property,fun y hy => ⟨i.symm ⟨y,hy⟩,by simp⟩,?_,?_⟩
  · intro e
    have h := congrArg (fun G : Multigraph Y (K.inducedEdges Y) => G.ends (j e)) eq
    have h1 := congrArg (fun p : Y × Y => p.1.val) h
    have h2 := congrArg (fun p : Y × Y => p.2.val) h
    simp only [reindex,inducedOn,Equiv.symm_apply_apply] at h1 h2
    exact Prod.ext h1.symm h2.symm
  · intro f h1 h2
    exact ⟨j.symm ⟨f,K.mem_inducedEdges.mpr ⟨h1,h2⟩⟩,by simp⟩

variable [Fintype V] [Fintype E]

/-- The old vertices mapped into a subset of `Y` are as many as that subset. -/
theorem card_pull {ι : V → V'} (hι : Function.Injective ι) (onto : ∀ y ∈ Y, ∃ v, ι v = y)
    {A : Finset V'} (sub : A ⊆ Y) : (univ.filter fun v => ι v ∈ A).card = A.card := by
  apply card_bij (fun v _ => ι v)
  · intro v hv
    exact (mem_filter.mp hv).2
  · intro a _ c _ h
    exact hι h
  · intro y hy
    obtain ⟨v,rfl⟩ := onto y (sub hy)
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩

/-- The copies of `L` inside the pulled-back set are the copies of `K`
inside the subset of `Y`. -/
theorem inducedEdgeCount_pull {ι : V → V'} {κ : E → E'} (hκ : Function.Injective κ)
    (ends : ∀ e, K.ends (κ e) = (ι (L.ends e).1,ι (L.ends e).2))
    (full : ∀ f, (K.ends f).1 ∈ Y → (K.ends f).2 ∈ Y → ∃ e, κ e = f)
    {A : Finset V'} (sub : A ⊆ Y) :
    L.inducedEdgeCount (univ.filter fun v => ι v ∈ A) = K.inducedEdgeCount A := by
  unfold inducedEdgeCount
  apply card_bij (fun e _ => κ e)
  · intro e he
    have h := L.mem_inducedEdges.mp he
    apply K.mem_inducedEdges.mpr
    rw [ends e]
    exact ⟨(mem_filter.mp h.1).2,(mem_filter.mp h.2).2⟩
  · intro a _ c _ h
    exact hκ h
  · intro f hf
    have h := K.mem_inducedEdges.mp hf
    obtain ⟨e,rfl⟩ := full f (sub h.1) (sub h.2)
    rw [ends e] at h
    exact ⟨e,L.mem_inducedEdges.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,h.1⟩,mem_filter.mpr ⟨mem_univ _,h.2⟩⟩,rfl⟩

/-- A tight subset of `Y` pulls back to a tight set of `L`. -/
theorem tight_pull {ι : V → V'} {κ : E → E'} (hι : Function.Injective ι)
    (hκ : Function.Injective κ) (onto : ∀ y ∈ Y, ∃ v, ι v = y)
    (ends : ∀ e, K.ends (κ e) = (ι (L.ends e).1,ι (L.ends e).2))
    (full : ∀ f, (K.ends f).1 ∈ Y → (K.ends f).2 ∈ Y → ∃ e, κ e = f)
    {D : ℕ} {A : Finset V'} (sub : A ⊆ Y) (tight : K.Tight D A) :
    L.Tight D (univ.filter fun v => ι v ∈ A) := by
  unfold Tight
  rw [card_pull hι onto sub,inducedEdgeCount_pull hκ ends full sub]
  exact tight

end Multigraph

end Overfull.V64
