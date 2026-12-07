import Overfull.V69AlgorithmSlots
import Overfull.V69AlgorithmHeavy

/-! The nine-vertex test on the four contracted blocks, four forced
old vertices, and the proposed ninth vertex. The original vertex list
orders the five singleton slots, so each candidate needs one solver call. -/

namespace Overfull.V69.Algorithm

open Finset Overfull.V64 Overfull.V64.Multigraph

variable {n : ℕ}

def slotSets (X : Fin 4 → Finset (Fin n)) (W : Finset (Fin n)) :=
  univ.image X ∪ W.image ({·} : Fin n → Finset (Fin n))

def nineReject (μ : Sym2 (Fin n) → ℕ) (D : ℕ) (X : Fin 4 → Finset (Fin n)) (W : Finset (Fin n)) : Bool :=
  if W.card = 5 ∧ W ⊆ outside X then
    (BoundedOrder.color (blockTable μ (numberedBlocks X W)) D).isNone
  else false

open scoped Classical

variable {E : Type*} [Fintype E] {G : Multigraph (Fin n) E}
variable {μ : Sym2 (Fin n) → ℕ} (weights : ∀ p, μ p = (G.bundle p).card)

include weights
theorem nineReject_sound {D : ℕ} {X : Fin 4 → Finset (Fin n)} (family : G.TightFamily D X)
    {W : Finset (Fin n)} (reject : nineReject μ D X W) : ¬ G.Colorable D := by
  intro colored
  unfold nineReject at reject
  split at reject
  next good =>
    have ok := colorable_blockTable weights colored _ (numbered_disjoint family.2 good.2) (numbered_tight family W)
    cases h : BoundedOrder.color (blockTable μ (numberedBlocks X W)) D <;> simp [h] at ok reject
  next => contradiction

omit weights in
private theorem singleton_surjects {W : Finset (Fin n)} {T : Finset PetersenVertex}
    (five : W.card = 5) (five' : T.card = 5)
    (F : PetersenVertex → Finset (Fin n)) (singleton : ∀ a ∈ T, ∃ v, F a = {v})
    (all : ∀ w ∈ W, ∃ a ∈ T, F a = {w}) : ∀ a ∈ T, F a ⊆ W := by
  have sub : W ⊆ T.biUnion F := by
    intro w hw
    obtain ⟨a,ha,eq⟩ := all w hw
    exact mem_biUnion.mpr ⟨a,ha,eq ▸ mem_singleton_self w⟩
  have size : (T.biUnion F).card ≤ W.card := calc
    _ ≤ ∑ a ∈ T,(F a).card := card_biUnion_le
    _ = ∑ _a ∈ T,1 := sum_congr rfl fun a ha => by obtain ⟨v,hv⟩ := singleton a ha; simp [hv]
    _ = W.card := by simp [five',five]
  have eq := eq_of_subset_of_card_le sub size
  exact fun a ha v hv => eq ▸ mem_biUnion.mpr ⟨a,ha,hv⟩

theorem nineReject_complete {D : ℕ} {X : Fin 4 → Finset (Fin n)} (family : G.TightFamily D X)
    {S : Finset (Fin n) × Finset E} (desc : G.DescribedObstruction D X S) :
    nineReject μ D X (S.1 \ univ.biUnion X) := by
  let W := S.1 \ univ.biUnion X
  obtain ⟨_,_,_,five,b,R,z,obs,q⟩ := desc
  obtain ⟨data,named,blocks⟩ := q.outsideQuotient_with_blocks G (fun i => (family.1 i).2)
  have size : W.card = 5 := by convert! five using 1; congr! 6
  have cover (w) (hw : w ∈ W) := named w (by convert! hw using 1; congr! 6)
  have inW := singleton_surjects size data.five (vertexFiber data.project) data.single cover
  let _ : DecidableEq PetersenVertex := fun u v => Classical.propDecidable (u=v)
  let Z := (univ : Finset PetersenVertex).erase z
  have sizeZ : Fintype.card Z = 9 := by
    rw [Fintype.card_coe,card_erase_of_mem (mem_univ z),card_univ]
    decide
  let e : Fin 9 ≃ Z := Fintype.equivOfCardEq (by rw [Fintype.card_fin,sizeZ])
  let B (i : Fin 9) := vertexFiber data.project (e i).val
  have neq (i) : (e i).val ≠ z := (mem_erase.mp (e i).property).1
  have ne {i j : Fin 9} (h : i ≠ j) : (e i).val ≠ (e j).val := fun eq => h (e.injective (Subtype.ext eq))
  have valid (i : Fin 9) : B i ∈ slotSets X W := by
    rcases blocks (e i).val (neq i) with small | ⟨k,hk⟩
    · obtain ⟨w,hw⟩ := data.single _ small
      have inside := inW _ small (hw ▸ mem_singleton_self w)
      exact mem_union_right _ (mem_image.mpr ⟨w,inside,hw.symm⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨k,mem_univ _,hk.symm⟩)
  have apart (i j) (h : i ≠ j) : Disjoint (B i) (B j) := by
    exact disjoint_left.mpr fun _ hi hj => ne h ((mem_vertexFiber.mp hi).symm.trans (mem_vertexFiber.mp hj))
  have pair (i j) (h : i ≠ j) :
      (G.edgesBetween (B i) (B j)).card = (R.vertexDeletion z).multiplicity (e i) (e j) := by
    trans R.multiplicity (e i).val (e j).val
    · apply Eq.trans (G.edgesBetween_fibers data.project (ne h))
      convert! data.pairs _ _ (neq i) (neq j) using 1
      congr! 5
    · exact (R.multiplicity_inducedOn Z _ _).symm
  let F := numberedBlocks X W
  have position (j : Fin 9) : ∃ t, F t = B j := by
    rcases mem_union.mp (valid j) with big | small
    · obtain ⟨i,_,hi⟩ := mem_image.mp big
      exact ⟨labels W (.inl i),(numbered_left ..).trans hi⟩
    · obtain ⟨w,hw,eq⟩ := mem_image.mp small
      exact ⟨labels W (.inr ⟨w,hw⟩),(numbered_right ..).trans eq⟩
  let f (j : Fin 9) := (position j).choose
  have atSlot (j) : F (f j) = B j := (position j).choose_spec
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have equal : B i = B j := (atSlot i).symm.trans ((congrArg F eq).trans (atSlot j))
    have tight := data.tight (e i).val (neq i)
    obtain ⟨v,hv⟩ := card_pos.mp tight.1.pos
    exact disjoint_left.mp (apart i j ne) hv (equal ▸ hv)
  let re := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp [size]⟩)
  have old : W ⊆ outside X := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  have reg (i j) (ne : i ≠ j) : (G.edgesBetween (F i) (F j)).card =
      (R.vertexDeletion z).multiplicity (e (re.symm i)) (e (re.symm j)) := by
    obtain ⟨a,rfl⟩ := re.surjective i
    obtain ⟨b,rfl⟩ := re.surjective j
    simp only [Equiv.symm_apply_apply]
    change (G.edgesBetween (F (f a)) (F (f b))).card = _
    rw [atSlot,atSlot]
    exact pair a b (fun eq => ne (congrArg re eq))
  have bad := mt (blockTable_named weights (R.vertexDeletion z) (re.symm.trans e) F
    (numbered_disjoint family.2 old) reg D).mp (obs.not_colorable_vertexDeletion z)
  change nineReject μ D X W
  rw [nineReject,ite_eq_left (And.intro size old)]
  cases h : BoundedOrder.color (blockTable μ F) D <;> simp [F] at h bad ⊢
  simp_all

end Overfull.V69.Algorithm
