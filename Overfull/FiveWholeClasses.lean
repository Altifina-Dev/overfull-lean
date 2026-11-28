import Overfull.FiveMatchAugment
import Overfull.FiveRepairPhysical

/-! The augmented inventory is partitioned by actual original colors.
Every unmarked group is built from the class cut parities. Selecting
at most thirty whole colors yields a native five-label decomposition
on the original edge identifiers. -/

namespace Overfull.BoundaryAugment

open Finset ContractCircuit ColorCircuits FiveActual FiveCorners RepairClasses
open scoped Classical

variable {V P E T : Type} [Fintype T] {d : ℕ}

private theorem tag_sum {I F : Type*} (S : Finset I) (f : I→F) :
    S.val.map f = ∑ i∈S,({f i}:Multiset F) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => simp [hi,ih,Multiset.singleton_add]

def inventory (R : Finset E) : Finset (AuxEdge E T d) := R.disjSum univ

theorem all_copies (R : Finset E) : full (T:=T) d R.val=(inventory (T:=T) (d:=d) R).val := by
  change R.val.map Sum.inl+(∑ t:T,sheet d t)=R.val.map Sum.inl+univ.val.map Sum.inr
  apply congrArg (R.val.map Sum.inl+·)
  rw [tag_sum,Fintype.sum_prod_type]
  apply sum_congr rfl; intro t _
  exact tag_sum univ (fun i:Fin d=>(Sum.inr (t,i) : AuxEdge E T d))

def originalColor (paint : E→Fin d) : AuxEdge E T d→Fin d := Sum.elim paint Prod.snd

noncomputable def realClass (R : Finset E) (paint : E→Fin d) (c : Fin d) := R.filter (fun e=>paint e=c)

theorem class_fiber (R : Finset E) (paint : E→Fin d) (c : Fin d) :
    classEdges (T:=T) (realClass R paint c) c =
      (inventory R).filter (fun e=>originalColor paint e=c) := by
  classical
  ext e
  rw [mem_filter]
  rcases e with e|⟨t,i⟩ <;> simp [class_inl,class_inr,inventory,originalColor,realClass]

theorem class_partition (R : Finset E) (paint : E→Fin d) :
    (∑ c:Fin d,(classEdges (T:=T) (realClass R paint c) c).val)=(inventory R).val := by
  classical
  let W := inventory (T:=T) (d:=d) R
  let name := originalColor (T:=T) paint
  have eq := sum_fiberwise W name (fun e=>({e}:Multiset (AuxEdge E T d)))
  have each (s : Finset (AuxEdge E T d)) : ∑ e∈s,({e}:Multiset (AuxEdge E T d))=s.val := by
    simp
  simp_rw [each] at eq
  simpa only [class_fiber] using eq

/-- Complete physical Step 3. In particular, neither admissibility of
the two-color union nor circuits of the unmarked classes are assumed. -/
theorem repair_crossings (A : System L P E) (pin : T→Bool→L) (R : Finset E) (paint : E→Fin d)
    (a b : Fin d) (ab : a≠b)
    (matching : ∀ c, Matching A (realClass R paint c))
    (loopless : ∀ e∈R,(A.left e).1≠(A.right e).1) (properPair : ∀ t,pin t false≠pin t true)
    (good : ∀ c,c≠a → c≠b → ∀ s,(cut A (realClass R paint c).val s).card%2=(splitTypes pin s).card%2)
    (even : EvenCuts (system A pin d) (full (T:=T) d R.val))
    (adm : Admissible (system A pin d) (full (T:=T) d R.val)) :
    ∃ (K : Finset (Fin d)) (cs : List (Circuit (system A pin d))) (res : Finset (AuxEdge E T d)),
      a∈K ∧ b∈K ∧ K.card≤32 ∧ (cs.map Circuit.edges).sum+res.val =
        ∑ c∈K,(classEdges (T:=T) (realClass R paint c) c).val ∧
      (res=∅ ∨ Nonempty (Exceptional (system A pin d) res)) := by
  classical
  let others := ((univ : Finset (Fin d)).erase a).erase b
  let B := system A pin d
  let rows (c : Fin d) := classEdges (T:=T) (realClass R paint c) c
  have apart (c : others) : c.val≠a ∧ c.val≠b :=
    ⟨(mem_erase.mp (mem_erase.mp c.property).2).1,(mem_erase.mp c.property).1⟩
  have decomp (c : others) : HasDecomposition B (rows c).val :=
    class_circuits (d:=d) A pin (by simp) (realClass R paint c) c.val (matching c)
      (fun e he=>loopless e (mem_filter.mp he).1) properPair (good c (apart c).1 (apart c).2)
  choose groups groupEq using decomp
  have total : (rows a).val+(rows b).val+∑ i:others,classBag B (groups i)=(inventory R).val := by
    change _+_+∑ i:others,((groups i).map Circuit.edges).sum=_
    simp_rw [groupEq]
    rw [show (∑ i:others,(rows i.val).val)=∑ i∈others,(rows i).val by
      rw [show (univ : Finset others)=others.attach by ext i; simp]
      exact sum_attach others (fun i=>(rows i).val)]
    have cutB := add_sum_erase (univ.erase a) (fun i=>(rows i).val) (mem_erase.mpr ⟨ab.symm,mem_univ b⟩)
    have cutA := add_sum_erase univ (fun i=>(rows i).val) (mem_univ a)
    change (rows b).val+(∑ i∈others,(rows i).val)=_ at cutB
    rw [add_assoc,cutB,cutA]
    exact class_partition R paint
  have simple (e) (he : e∈(inventory (T:=T) (d:=d) R)) : (B.left e).1≠(B.right e).1 := by
    rcases e with e|⟨t,c⟩
    · apply loopless e; simpa [inventory] using he
    · exact properPair t
  obtain ⟨keep,cs,res,limit,eq,endCase⟩ := physical_two B (inventory R) (rows a) (rows b) groups total simple
    (class_matching A pin _ _ (matching a)) (class_matching A pin _ _ (matching b))
    (all_copies (T:=T) (d:=d) R ▸ even) (all_copies (T:=T) (d:=d) R ▸ adm)
  let added := keep.map (Function.Embedding.subtype fun c=>c∈others)
  have absentA : a∉added := by
    rintro h; obtain ⟨i,_,x⟩ := mem_map.mp h; exact (apart i).1 x
  have absentB : b∉added := by
    rintro h; obtain ⟨i,_,x⟩ := mem_map.mp h; exact (apart i).2 x
  have size : added.card=keep.card := card_map _
  refine ⟨insert a (insert b added),cs,res,by simp,by simp,?_,?_,endCase⟩
  · rw [card_insert_of_notMem (by simp [ab,absentA]),card_insert_of_notMem absentB,size]; omega
  · change _=(∑ c∈insert a (insert b added),(rows c).val)
    rw [sum_insert (by simp [ab,absentA]),sum_insert absentB,eq,add_assoc]
    change _+(_+∑ i∈keep,((groups i).map Circuit.edges).sum)=_
    simp_rw [groupEq]
    rw [show (∑ c∈added,(rows c).val)=∑ i∈keep,(rows i.val).val from sum_map ..]

end Overfull.BoundaryAugment
