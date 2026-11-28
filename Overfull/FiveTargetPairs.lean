import Overfull.FiveAssignedTargets
import Overfull.FiveAugment

/-! The auxiliary pair types crossing a label union have the parity
of its adjusted target. An odd label occurs at exactly one paired end. -/

namespace Overfull.BoundaryCrossing

open Finset ContractCircuit
open scoped Classical
open private sum_mod from Overfull.FiveAssignedTargets

variable {V B L T : Type*} [Fintype V] [Fintype B] [Fintype L] [DecidableEq L]

noncomputable def singleWeight (old : V→Option B) (component : B→L) (lab : V→L) (p : B→ℕ) (i : L) :=
  ((univ.filter (fun v=>old v=none)).filter (fun v=>lab v=i)).card+
    ∑ b∈univ.filter (fun b=>component b=i),p b

noncomputable def oddLabels (old : V→Option B) (component : B→L) (lab : V→L) (p : B→ℕ) :=
  univ.filter (fun i => singleWeight old component lab p i%2=1)

private theorem partition_weights {X : Type*} (K : Finset X) (f : X→L) (w : X→ℕ) (s : L→Bool) :
    ∑ x∈K.filter (fun x=>s (f x)=true),w x =
      ∑ i∈univ.filter (fun i=>s i=true),∑ x∈K.filter (fun x=>f x=i),w x := by
  classical
  have grouped := sum_fiberwise (K.filter (fun x=>s (f x)=true)) f w
  rw [←grouped,sum_filter]
  apply sum_congr rfl; intro i _
  have fiber : (K.filter (fun x=>s (f x)=true)).filter (fun x=>f x=i) =
      if s i then K.filter (fun x=>f x=i) else ∅ := by
    ext x
    by_cases h : f x=i <;> cases hi : s i <;> simp [h,hi]
  rw [fiber]; cases h : s i <;> simp

theorem sum_singleWeights (old : V→Option B) (component : B→L) (lab : V→L) (p : B→ℕ) (s : L→Bool) :
    target old component lab p s=∑ i∈univ.filter (fun i=>s i=true),singleWeight old component lab p i := by
  classical
  let U := univ.filter (fun v=>old v=none)
  have eq : exceptions old lab s=U.filter (fun v=>s (lab v)=true) := by
    ext v; simp [exceptions,U,portion,and_comm]
  have a := partition_weights U lab (fun _=>1) s
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at a
  have b := partition_weights univ component p s
  unfold target groups singleWeight
  rw [eq,a,b,sum_add_distrib]

theorem target_odd_count (old : V→Option B) (component : B→L) (lab : V→L) (p : B→ℕ) (s : L→Bool) :
    target old component lab p s%2=((oddLabels old component lab p).filter (fun i=>s i=true)).card%2 := by
  classical
  let W := univ.filter (fun i=>s i=true)
  let O := oddLabels old component lab p
  have each (i : L) : singleWeight old component lab p i%2=(if i∈O then 1 else 0)%2 := by
    by_cases h : i∈O
    · simpa [h] using (mem_filter.mp h).2
    · have even : singleWeight old component lab p i%2≠1 := fun bad=>h (mem_filter.mpr ⟨mem_univ _,bad⟩)
      simp [h]; omega
  have eq := sum_mod W _ _ (fun i _=>each i)
  rw [sum_singleWeights]
  change (∑ i∈W,singleWeight old component lab p i)%2=_
  rw [eq,←sum_filter]
  have swap : W.filter (fun i=>i∈O)=O.filter (fun i=>s i=true) := by ext i; simp [W,and_comm]
  rw [swap]; simp [O]

/-- The chosen pairs may be ordered in either direction. Their
auxiliary cut parity is independent of the choice of partner. -/
theorem pairs_target [Fintype T] (old : V→Option B) (component : B→L) (lab : V→L) (p : B→ℕ)
    (pair : T×Bool ≃ oddLabels old component lab p) (s : L→Bool) :
    (BoundaryAugment.splitTypes (fun t b=>(pair (t,b)).val) s).card%2=target old component lab p s%2 := by
  classical
  let O := oddLabels old component lab p
  let bit (i : L) := if s i then 1 else 0
  let hit (t : T) (b : Bool) := bit (pair (t,b)).val
  have total : ∑ t : T,(hit t true+hit t false)=(O.filter (fun i=>s i=true)).card := by
    have re := Equiv.sum_comp pair (fun i=>bit i.val)
    simp only [Fintype.sum_prod_type,Fintype.sum_bool] at re
    change (∑ t : T,(hit t true+hit t false))=(∑ i:O,bit i.val) at re
    rw [re]
    change (∑ i∈O.attach,bit i.val)=_
    rw [sum_attach]
    unfold bit; rw [←sum_filter]; simp
  let cross (t : T) : ℕ := if s (pair (t,false)).val≠s (pair (t,true)).val then 1 else 0
  have same (t : T) : cross t%2=(hit t true+hit t false)%2 := by
    cases h : s (pair (t,false)).val <;> cases k : s (pair (t,true)).val <;> simp [cross,hit,bit,h,k]
  have eq := sum_mod univ cross (fun t=>hit t true+hit t false) (fun t _=>same t)
  have marked : ∑ t : T, cross t=(BoundaryAugment.splitTypes (fun t b=>(pair (t,b)).val) s).card := by
    unfold cross BoundaryAugment.splitTypes; rw [←sum_filter]; simp
  rw [marked,total] at eq
  exact eq.trans (target_odd_count old component lab p s).symm

end Overfull.BoundaryCrossing
