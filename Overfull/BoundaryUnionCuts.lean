import Overfull.BoundaryInitialLabels
import Overfull.BoundaryInitialCuts
import Overfull.FiveAssignedTargets

/-! A union of original parts and exceptional vertices in the private-leaf graph. -/

namespace Overfull.BoundaryApplication
open Finset SimpleGraph BoundaryCrossing
open scoped Classical

variable {n d k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (part : Fin n → Option (Fin k))

private noncomputable def fiber (hk : k≤4) (i : Fin 5) : Finset (Fin n) :=
  univ.filter fun v => (part v).map (partLabel hk) = some i

private theorem fiber_target (hk : k≤4) (i : Fin 5) :
    labelTarget part i=(fiber part hk i).card + if i=4 then n else 0 := by
  classical
  by_cases active : i.val<k
  · let j : Fin k := ⟨i.val,active⟩
    have idx : i=partLabel hk j := Fin.ext rfl
    have ne : i≠4 := by
      intro e
      have eq : i.val=4 := congrArg Fin.val e
      omega
    have f : fiber part hk i=univ.filter fun v => part v=some j := by
      ext x
      simp only [fiber,mem_filter,mem_univ,true_and]
      cases hx : part x with
      | none => simp
      | some z =>
        have inj : partLabel hk z=partLabel hk j ↔ z=j :=
          ⟨fun h => Fin.ext (congrArg (fun v : Fin 5 => v.val) h),congrArg _⟩
        simp [idx,inj]
    rw [f,ite_eq_right ne,add_zero,idx,target_core]
  · have empty : fiber part hk i=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x
      simp only [fiber,mem_filter,mem_univ,true_and]
      cases hx : part x with
      | none => simp
      | some z =>
        have ne : partLabel hk z ≠ i := fun e => active ((congrArg Fin.val e) ▸ z.isLt)
        simp [ne]
    rw [empty,card_empty,zero_add]
    by_cases leaf : i=4 <;> simp [labelTarget,leaf,active]

/-- The native base-cut hypotheses for the exact union used by the
assigned crossing graph. The formula counts an included private-leaf
part with target n, whatever its actual size. -/
theorem union_cut_tests {α : ℝ} (h : BoundaryRepairData (d := d) α G part)
    (T : Finset (LabelVertices G d)) (I : Finset (Fin 5))
    (exceptions : ∀ v∈T, initialLabel G part h.parts.2.1 v = none) :
    let W := unionParts (initialLabel G part h.parts.2.1) T I
    let cut := graphCutEdges (boundaryGraph G d part) W
    let target := T.card+∑ i∈I,labelTarget part i
    (target%2=1 → d≤cut.card) ∧
      (target%2=0 → ∀ v, 2*(cut.filter fun e => v∈e).card≤cut.card) := by
  classical
  let hk := h.parts.2.1
  let U := univ.filter fun v : Fin n => (Sum.inl v : LabelVertices G d)∈T
  let S := U ∪ I.biUnion (fiber part hk)
  let W := unionParts (initialLabel G part hk) T I
  have noLeaf (l : Σ v, Fin (d-G.degree v)) : Sum.inr l∉T := by
    intro hl
    have eq := exceptions _ hl
    change some (4 : Fin 5)=none at eq
    contradiction
  have Tlift : U.map Function.Embedding.inl=T := by
    ext v
    cases v with
    | inl x => simp [U]
    | inr l => simp [noLeaf]
  have original (x : Fin n) : Sum.inl x∈W ↔ x∈S := by
    simp only [W,unionParts,S,U,fiber,mem_union,mem_filter,mem_univ,true_and,mem_biUnion]
    rfl
  have leaf (l : Σ v, Fin (d-G.degree v)) : Sum.inr l∈W ↔ decide (4∈I)=true := by
    simp only [W,unionParts,mem_union,mem_filter,mem_univ,true_and]
    simp [noLeaf,initialLabel]
  have whole : WholeParts part S := by
    intro i u v hu hv
    have outside (z : Fin n) (hz : part z=some i) : (Sum.inl z : LabelVertices G d)∉T := by
      intro ht
      have hh := exceptions _ ht
      simp [initialLabel,hz] at hh
    simp [S,U,fiber,hu,hv,outside u hu,outside v hv]
  have disj : Disjoint U (I.biUnion (fiber part hk)) := by
    apply Finset.disjoint_left.mpr
    intro v uv bv
    obtain ⟨i,_,mem⟩ := mem_biUnion.mp bv
    have into := exceptions (.inl v) ((mem_filter.mp uv).2)
    have impossible : (none : Option (Fin 5))=some i :=
      into.symm.trans ((mem_filter.mp mem).2)
    contradiction
  have apart : (I:Set (Fin 5)).PairwiseDisjoint (fiber part hk) := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro v iv jv
    exact ne (Option.some.inj (((mem_filter.mp iv).2).symm.trans (mem_filter.mp jv).2))
  have card : S.card=T.card+∑ i∈I,(fiber part hk i).card := by
    have eq := congrArg Finset.card Tlift
    simpa [S,card_union_of_disjoint disj,card_biUnion apart] using
      congrArg (fun x => x+∑ i∈I,(fiber part hk i).card) (show U.card=T.card by simpa using eq)
  have sum : T.card+∑ i∈I,labelTarget part i =
      S.card + if decide (4∈I) then n else 0 := by
    simp_rw [fiber_target part hk]
    rw [sum_add_distrib,card,add_assoc]
    simp [eq_comm]
  have bound := initial_cut_tests G part h W S (decide (4∈I)) original leaf whole
  simpa only [sum] using bound

end Overfull.BoundaryApplication
