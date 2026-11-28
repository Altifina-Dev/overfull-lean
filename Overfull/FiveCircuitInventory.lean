import Overfull.FiveWholeClasses

/-! Native circuit inventories after selecting and restoring whole
classes. The retained and ordinary circuits have canonical finite
indices given by their actual positions in the decomposition list. -/

namespace Overfull.FiveInventory

open Finset ContractCircuit
open scoped Classical
open private entry from Overfull.FourContract

variable {V P E C : Type} (A : System V P E)

def bag (cs : List (Circuit A)) := (cs.map Circuit.edges).sum

theorem bag_append (s t : List (Circuit A)) :
    bag A (s++t)=bag A s+bag A t := by simp [bag]

private theorem subset_tail (head : Circuit A) (tail : List (Circuit A)) :
    bag A tail≤bag A (head::tail) := by simp [bag]

theorem owner (cs : List (Circuit A)) (nd : (bag A cs).Nodup) (e : E) :
    e∈bag A cs ↔ ∃! i : Fin cs.length,e∈(cs.get i).edges := by
  classical
  induction cs with
  | nil => simp [bag,existsUnique_iff_exists]
  | cons head tail ih =>
    have separate := Multiset.nodup_add.mp (show (head.edges+bag A tail).Nodup from nd)
    have tailOwn := ih separate.2.1
    have side (i : Fin tail.length) (h : e∈(tail.get i).edges) : e∈bag A tail :=
      Multiset.mem_of_le (entry Circuit.edges tail (List.get_mem tail i)) h
    have split : e∈bag A (head::tail) ↔ e∈head.edges ∨ e∈bag A tail := Multiset.mem_add
    rw [split]
    constructor
    · rintro (first|last)
      · refine ⟨0,first,?_⟩
        intro i hi
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact (Multiset.disjoint_left.mp separate.2.2 first (side j hi)).elim
      · obtain ⟨j,hj,single⟩ := tailOwn.mp last
        refine ⟨j.succ,hj,?_⟩
        intro i hi
        cases i using Fin.cases with
        | zero => exact (Multiset.disjoint_left.mp separate.2.2 hi last).elim
        | succ k => exact congrArg Fin.succ (single k hi)
    · rintro ⟨i,hi,_⟩
      cases i using Fin.cases with
      | zero => exact Or.inl hi
      | succ j => exact Or.inr (side j hi)

theorem all_owners (cs : List (Circuit A)) (all R : Finset E) (eq : bag A cs+R.val=all.val) :
    (∀ e∈all,e∈R ∨ ∃ i : Fin cs.length,e∈(cs.get i).edges) ∧
    (∀ i j : Fin cs.length,∀ e,e∈(cs.get i).edges → e∈(cs.get j).edges → i=j) ∧
    ∀ i : Fin cs.length,Disjoint R.val (cs.get i).edges := by
  have nd := all.nodup
  rw [←eq] at nd
  obtain ⟨head,_,dis⟩ := Multiset.nodup_add.mp nd
  have there (i : Fin cs.length) {e : E} (h : e∈(cs.get i).edges) : e∈bag A cs :=
    Multiset.mem_of_le (entry Circuit.edges cs (List.get_mem cs i)) h
  refine ⟨?_,?_,?_⟩
  · intro e h
    rcases Multiset.mem_add.mp (eq.symm ▸ h : e∈bag A cs+R.val) with a|r
    · exact Or.inr ((owner A cs head e).mp a).exists
    · exact Or.inl r
  · intro i j e hi hj
    exact ((owner A cs head e).mp (there i hi)).unique hi hj
  · intro i
    exact Multiset.disjoint_left.mpr (fun a b=>Multiset.disjoint_left.mp dis (there i b) a)

noncomputable def rows (K : Finset C) (groups : C→List (Circuit A)) : List (Circuit A) :=
  K.toList.flatMap groups

theorem rows_bag (K : Finset C) (groups : C→List (Circuit A)) :
    bag A (rows A K groups)=∑ c∈K,bag A (groups c) := by
  classical
  have assemble (l : List C) : bag A (l.flatMap groups)=(l.map (fun c=>bag A (groups c))).sum := by
    induction l with
    | nil => simp [bag]
    | cons c l ih => rw [List.flatMap_cons,bag_append,ih]; rfl
  rw [rows,assemble]
  change ((K.toList.map (fun c=>bag A (groups c)) : List (Multiset E)) : Multiset (Multiset E)).sum=_
  rw [←Multiset.map_coe,Finset.coe_toList]
  rfl

/-- Keeping the marked repair block as well as any other selected
color classes leaves exactly the same original exceptional residual. -/
theorem regroup [DecidableEq C] (K M : Finset C) (inc : M⊆K) (row : C→Multiset E)
    (repair : List (Circuit A)) (res : Finset E) (old : C→List (Circuit A))
    (fixed : bag A repair+res.val=∑ c∈M,row c)
    (pieces : ∀ c∈K\M,bag A (old c)=row c) :
    bag A (repair++rows A (K\M) old)+res.val=∑ c∈K,row c := by
  rw [bag_append,rows_bag]
  have restore := sum_congr rfl pieces
  rw [restore,add_right_comm,fixed,add_comm,sum_sdiff inc]

/-- Replace one designated donor circuit and the remaining exceptional
edges by their joint decomposition; all other circuits retain their
individual identities. -/
theorem replace_one [DecidableEq (Circuit A)] (cs : List (Circuit A)) (donor : Circuit A)
    (inside : donor∈cs) (res : Finset E) (absorbed : HasDecomposition A (res.val+donor.edges)) :
    ∃ result : List (Circuit A),bag A result=bag A cs+res.val ∧
      ∀ c∈cs,c≠donor → c∈result := by
  obtain ⟨other,repaired⟩ := absorbed
  have removed (ls : List (Circuit A)) (mem : donor∈ls) : donor.edges+bag A (ls.erase donor)=bag A ls := by
    induction ls with
    | nil => simp at mem
    | cons first tail ih =>
      by_cases eq : first=donor
      · subst first; simp [bag]
      · have h := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))
        rw [List.erase_cons_tail (by simpa using eq)]
        change donor.edges+(first.edges+bag A (tail.erase donor))=first.edges+bag A tail
        rw [add_left_comm,h]
  refine ⟨cs.erase donor++other,?_,?_⟩
  · rw [bag_append,show bag A other=_ from repaired,←removed cs inside]
    ac_rfl
  · intro c hc ne
    apply List.mem_append_left
    exact (List.mem_erase_of_ne ne).mpr hc

end Overfull.FiveInventory
