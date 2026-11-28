import Overfull.FiveAugment
import Overfull.FiveMatching

/-! Whole unmarked crossing color classes with one edge of each
auxiliary type per color. Their native circuit decompositions are
derived from the original matching and its cut parity. -/

namespace Overfull.BoundaryAugment

open Finset ContractCircuit ColorCircuits FiveActual
open scoped Classical
open private real_total from Overfull.FiveAugment

variable {V P E T : Type} [Fintype T] (A : System V P E) (pin : T→Bool→V) {d : ℕ}

def name (c : Fin d) : T ↪ AuxEdge E T d where
  toFun t := .inr (t,c)
  inj' := fun _ _ eq => congrArg Prod.fst (Sum.inr.inj eq)

omit [Fintype T] in
@[simp] theorem name_apply (c : Fin d) (t : T) : name (E:=E) c t=.inr (t,c) := rfl

noncomputable def classEdges (R : Finset E) (c : Fin d) : Finset (AuxEdge E T d) :=
  (R.map Function.Embedding.inl).disjUnion (univ.map (name c)) (by
    classical
    apply disjoint_left.mpr
    intro e he ha
    obtain ⟨f,_,rfl⟩ := mem_map.mp he
    obtain ⟨t,_,eq⟩ := mem_map.mp ha
    change (Sum.inr (t,c) : AuxEdge E T d)=.inl f at eq
    exact Sum.inr_ne_inl eq)

theorem class_inl (R : Finset E) (c : Fin d) (e : E) :
    (Sum.inl e : AuxEdge E T d)∈classEdges R c ↔ e∈R := by
  simp [classEdges,Finset.mem_map]

theorem class_inr (R : Finset E) (c i : Fin d) (t : T) :
    (Sum.inr (t,i) : AuxEdge E T d)∈classEdges R c ↔ i=c := by
  simp [classEdges,Finset.mem_map,eq_comm]

private theorem sheet_one (c : Fin d) (s : V→Bool) :
    slack (system A pin d) (univ.val.map (name c)) s (fun _=>false)=((splitTypes pin s).card:ℤ) := by
  classical
  simp only [slack,Multiset.map_map,Function.comp_apply]
  change (∑ t : T, score (s (pin t false)) (s (pin t true)) false)=_
  calc
    _ = ∑ t : T, (if s (pin t false)≠s (pin t true) then (1:ℤ) else 0) := by
      apply sum_congr rfl; intro t _
      by_cases h : s (pin t false)=s (pin t true) <;> simp [score,h]
    _ = _ := by rw [←sum_filter]; simp [splitTypes]

theorem class_even (R : Finset E) (c : Fin d)
    (parity : ∀ s,(RepairClasses.cut A R.val s).card%2=(splitTypes pin s).card%2) :
    EvenCuts (system A pin d) (classEdges (T:=T) R c).val := by
  intro s
  have add (u w : Multiset (AuxEdge E T d)) : slack (system A pin d) (u+w) s (fun _=>false)=
      slack (system A pin d) u s (fun _=>false)+slack (system A pin d) w s (fun _=>false) := by simp [slack]
  change Even (slack (system A pin d) (R.val.map Sum.inl+univ.val.map (name c)) s (fun _=>false))
  rw [add,real_total,sheet_one]
  have eq := parity s
  have h : Even ((RepairClasses.cut A R.val s).card+(splitTypes pin s).card) := by rw [Nat.even_iff]; omega
  exact_mod_cast h

theorem class_matching (R : Finset E) (c : Fin d) (m : Matching A R) :
    Matching (system A pin d) (classEdges (T:=T) R c) := by
  intro p e he f hf a b
  obtain ⟨v,q|⟨t,z⟩⟩ := p
  · rcases e with e|⟨t,i⟩ <;> rcases f with f|⟨u,j⟩
    · apply congrArg Sum.inl
      apply m (v,q) e ((class_inl R c e).mp he) f ((class_inl R c f).mp hf)
      · simpa [system,Hits,place,Prod.ext_iff] using a
      · simpa [system,Hits,place,Prod.ext_iff] using b
    all_goals simp [system,Hits,Prod.ext_iff] at *
  · rcases e with e|⟨u,i⟩ <;> rcases f with f|⟨w,j⟩
    all_goals try simp [system,Hits,place,Prod.ext_iff] at a b
    have ue : u=t := by rcases a with h|h <;> tauto
    have we : w=t := by rcases b with h|h <;> tauto
    exact congrArg Sum.inr (Prod.ext (ue.trans we.symm) (((class_inr R c i u).mp he).trans ((class_inr R c j w).mp hf).symm))

/-- Selected or unselected, any complete unmarked class now has an
actual compatible circuit decomposition. -/
theorem class_circuits [Fintype V] (few : Fintype.card V≤5) (R : Finset E) (c : Fin d)
    (m : Matching A R) (loopless : ∀ e∈R,(A.left e).1≠(A.right e).1)
    (pairs : ∀ t : T,pin t false≠pin t true)
    (parity : ∀ s,(RepairClasses.cut A R.val s).card%2=(splitTypes pin s).card%2) :
    HasDecomposition (system A pin d) (classEdges (T:=T) R c).val := by
  apply matching_circuits _ _ univ (by simpa using few) (fun _ _ => ⟨mem_univ _,mem_univ _⟩) ?_
    (class_matching A pin R c m) (class_even A pin R c parity)
  intro e he
  rcases e with e|⟨t,i⟩
  · exact loopless e ((class_inl R c e).mp he)
  · exact pairs t

end Overfull.BoundaryAugment
