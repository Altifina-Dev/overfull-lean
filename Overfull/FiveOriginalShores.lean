import Overfull.FiveMatching
import Overfull.BoundaryInitialLabels

/-! The unique chart of the five occupied components, and the four
disjoint even shores in the original graph in the zero-target case. -/

namespace Overfull.BoundaryCrossing

open Finset SimpleGraph FiveActual FiveCorners ContractCircuit BoundaryApplication
open scoped Classical
open private mem_bank from Overfull.FiveActual

variable {P E : Type} {A : System L P E} {R : Finset E}

theorem five_original_tags {k : ℕ} (hk : k≤4) (X : Exceptional A R) (component : L→L)
    (represented : ∀ e∈R,∀ v,incident A v e → ∃ i : L,(i.val<k ∨ i=4) ∧ component i=v) :
    k=4 ∧ Function.Bijective component := by
  classical
  let active := univ.filter fun i : L=>i.val<k ∨ i=4
  have onto (v : L) : ∃ i∈active,component i=v := by
    have other : ∀ v : L,∃ w : L,v≠w := by decide
    obtain ⟨w,ne⟩ := other v
    have pos := X.single v w ne
    obtain ⟨e,he⟩ := card_pos.mp (by omega : 0<((actual A R).bank v w).card)
    obtain ⟨inR,_,j⟩ := (mem_bank A R v w e).mp he
    have incidentAt : incident A v e := j.elim (fun x=>Or.inl x.1) (fun x=>Or.inr x.2)
    obtain ⟨i,hi,eq⟩ := represented e inR v incidentAt
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,eq⟩
  have all : active.image component=univ := eq_univ_of_forall (fun v=>mem_image.mpr (onto v))
  have upper : 5≤active.card := by
    have le := card_image_le (s:=active) (f:=component)
    rw [all,card_univ,Fintype.card_fin] at le
    exact le
  have full : active=univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using upper)
  have three : (3:L)∈active := full ▸ mem_univ _
  have num : 3<k := (mem_filter.mp three).2.resolve_right (by decide)
  have surj : Function.Surjective component := fun v=>by obtain ⟨i,_,eq⟩ := onto v; exact ⟨i,eq⟩
  exact ⟨by omega,⟨(Finite.injective_iff_surjective).mpr surj,surj⟩⟩

variable {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (part : Fin n→Option (Fin 4)) (component : L→L) (lab : LabelVertices G d→L)

noncomputable def originalShore (i : Fin 4) : Finset (Fin n) :=
  univ.filter fun v=>lab (.inl v)=component (partLabel (by decide) i)

noncomputable def origExceptional (i : Fin 4) : Finset (Fin n) :=
  (originalShore G component lab i).filter fun v=>part v=none

theorem original_shores {α : ℝ} (data : BoundaryRepairData (d:=d) α G part)
    (dense : 12<(1-α)*(d:ℝ)) (inject : Function.Injective component)
    (fixed : ∀ u b,initialLabel G part (by decide) u=some b → lab u=component b)
    (zero : ∀ i : Fin 4,((origExceptional G part component lab i).card+labelTarget part (partLabel (by decide) i))%2=0) :
    let S := originalShore G component lab
    (∀ i,WholeParts part (S i)) ∧ (∀ i j,i≠j → Disjoint (S i) (S j)) ∧
      ∀ i,12<(S i).card ∧ Even (S i).card := by
  classical
  let S := originalShore G component lab
  let tag := partLabel (k:=4) (by decide)
  have tags : Function.Injective tag := fun _ _ eq=>Fin.ext (congrArg (fun j : Fin 5=>j.val) eq)
  have atCore {v : Fin n} {j : Fin 4} (hv : part v=some j) : lab (.inl v)=component (tag j) :=
    fixed (.inl v) _ (by simp [initialLabel,hv,tag])
  have coreHere (i j : Fin 4) (v : Fin n) (hv : part v=some j) : v∈S i ↔ j=i := by
    change v∈univ.filter (fun v : Fin n=>lab (.inl v)=component (tag i)) ↔ _
    simp [atCore hv,inject.eq_iff,tags.eq_iff]
  refine ⟨?_,?_,?_⟩
  · intro i j u v hu hv; exact (coreHere i j u hu).trans (coreHere i j v hv).symm
  · intro i j ne
    apply Finset.disjoint_left.mpr; intro v vi vj
    exact ne (tags (inject ((mem_filter.mp vi).2.symm.trans (mem_filter.mp vj).2)))
  · intro i
    let core := univ.filter fun v=>part v=some i
    let U := origExceptional G part component lab i
    have sub : core⊆S i := fun v hv=>(coreHere i i v (mem_filter.mp hv).2).mpr rfl
    have partition : U∪core=S i := by
      ext v; constructor
      · intro h; rcases mem_union.mp h with u|c
        · exact (mem_filter.mp u).1
        · exact sub c
      · intro h
        cases p : part v with
        | none => exact mem_union_left _ (mem_filter.mpr ⟨h,p⟩)
        | some j => obtain rfl := (coreHere i j v p).mp h; exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,p⟩)
    have dis : Disjoint U core := Finset.disjoint_left.mpr (by
      intro v hu hc
      have eq : (none : Option (Fin 4))=some i := (mem_filter.mp hu).2.symm.trans (mem_filter.mp hc).2
      cases eq)
    have sum : (S i).card=U.card+core.card := partition ▸ card_union_of_disjoint dis
    obtain ⟨u,hu⟩ := data.parts.2.2 i
    have volume := data.inside i u hu
    have bound : (univ.filter (fun v=>part v=some i ∧ G.Adj u v)).card≤core.card := card_le_card
      (fun _ h=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩)
    have realBound : (((univ.filter (fun v=>part v=some i ∧ G.Adj u v)).card:ℕ):ℝ)≤(core.card:ℝ) := by
      exact_mod_cast bound
    have gt' : (12:ℝ)<(core.card:ℝ) := dense.trans_le (volume.trans realBound)
    have gt : 12<core.card := by exact_mod_cast gt'
    have even := zero i
    rw [target_core] at even
    change (U.card+core.card)%2=0 at even
    exact ⟨gt.trans_le (card_le_card sub),Nat.even_iff.mpr (sum ▸ even)⟩

end Overfull.BoundaryCrossing
