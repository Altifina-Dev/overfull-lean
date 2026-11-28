import Overfull.FiveCircuitInventory
import Overfull.FiveTypeCounts

/-! The final selected lists cover precisely the selected whole-class
inventory. Each actual auxiliary copy has a unique owner, and every
unchanged retained list still contributes a separate one-type circuit. -/

namespace Overfull.BoundaryAugment

open Finset ContractCircuit ColorCircuits FiveInventory
open scoped Classical
open private entry from Overfull.FourContract

variable {V P E T : Type} [Fintype T] {d : ℕ} (A : System V P E) (pin : T→Bool→V)

noncomputable def chosen (R : Finset E) (tag : E→Fin d) (K : Finset (Fin d)) : Finset (AuxEdge E T d) :=
  (inventory R).filter (fun e=>originalColor tag e∈K)

theorem sum_rows (R : Finset E) (tag : E→Fin d) (K : Finset (Fin d)) :
    (∑ c∈K,(classEdges (T:=T) (realClass R tag c) c).val)=(chosen (T:=T) R tag K).val := by
  classical
  induction K using Finset.induction_on with
  | empty => simp [chosen]
  | insert c K hc ih =>
    let S := classEdges (T:=T) (realClass R tag c) c
    let F := chosen (T:=T) R tag K
    have eq : S∪F=chosen R tag (insert c K) := by
      ext e
      simp [S,F,class_fiber,chosen,and_or_left]
    have dis : Disjoint S F := by
      apply disjoint_left.mpr
      intro e he hf
      change e∈classEdges (T:=T) (realClass R tag c) c at he
      rw [class_fiber] at he
      have ec : originalColor tag e=c := (mem_filter.mp he).2
      exact hc (ec ▸ (mem_filter.mp hf).2)
    have join : S∪F=S.disjUnion F dis := by ext e; simp
    rw [sum_insert hc,ih,←eq,join]
    rfl

theorem final_owners (R : Finset E) (tag : E→Fin d) (K : Finset (Fin d)) (cs : List (Circuit (system A pin d)))
    (exactRows : bag (system A pin d) cs=∑ c∈K,(classEdges (T:=T) (realClass R tag c) c).val) :
    let idx := fun i : Fin cs.length=>cs.get i
    (∀ i j e,e∈(idx i).edges → e∈(idx j).edges → i=j) ∧
      (∀ e,(e∈R ∧ tag e∈K) ↔ ∃! i,(Sum.inl e : AuxEdge E T d)∈(idx i).edges) ∧
      (∀ t c,c∈K ↔ ∃! i,(Sum.inr (t,c) : AuxEdge E T d)∈(idx i).edges) ∧
      (∀ i e,(Sum.inl e : AuxEdge E T d)∈(idx i).edges → e∈R ∧ tag e∈K) ∧
      ∀ i t c,(Sum.inr (t,c) : AuxEdge E T d)∈(idx i).edges → c∈K := by
  classical
  let B := system A pin d
  let full := chosen (T:=T) R tag K
  have eq : bag B cs=full.val := exactRows.trans (sum_rows R tag K)
  have occurs (e : AuxEdge E T d) : e∈full ↔ ∃! i : Fin cs.length,e∈(cs.get i).edges := by
    have nd : (bag B cs).Nodup := by rw [eq]; exact full.nodup
    change e∈full.val ↔ _
    rw [←eq]
    exact owner B cs nd e
  have knows (i : Fin cs.length) (e : AuxEdge E T d) (he : e∈(cs.get i).edges) : e∈full := by
    change e∈full.val
    rw [←eq]
    exact Multiset.mem_of_le (entry Circuit.edges cs (List.get_mem cs i)) he
  have realE (e : E) : (Sum.inl e : AuxEdge E T d)∈full ↔ e∈R ∧ tag e∈K := by
    change Sum.inl e∈(inventory R).filter (fun e=>originalColor tag e∈K) ↔ _
    rw [mem_filter]
    simp [inventory,originalColor]
  have auxE (t : T) (c : Fin d) : (Sum.inr (t,c) : AuxEdge E T d)∈full ↔ c∈K := by
    change Sum.inr (t,c)∈(inventory R).filter (fun e=>originalColor tag e∈K) ↔ _
    rw [mem_filter]
    simp [inventory,originalColor]
  exact ⟨fun i j e he hf=>((occurs e).mp (knows i e he)).unique he hf,
    fun e=>(realE e).symm.trans (occurs _),fun t c=>(auxE t c).symm.trans (occurs _),
    fun i e h=>(realE e).mp (knows i _ h),fun i t c h=>(auxE t c).mp (knows i _ h)⟩

theorem intact_final (c : Fin d) (a b : T) (different : a≠b)
    (R : Finset E) (old final : List (Circuit (system A pin d)))
    (pieces : bag (system A pin d) old=(classEdges (T:=T) R c).val)
    (apart : ∀ C∈old,∀ u v : T,(.inr (u,c) : AuxEdge E T d)∈C.edges →
      (.inr (v,c) : AuxEdge E T d)∈C.edges → u=v)
    (survived : ∀ C∈old,C∈final)
    (only : ∀ i j : Fin final.length,∀ e,e∈(final.get i).edges → e∈(final.get j).edges → i=j) :
    ∀ i : Fin final.length,(.inr (a,c) : AuxEdge E T d)∈(final.get i).edges →
      ∀ c' : Fin d,(.inr (b,c') : AuxEdge E T d)∉(final.get i).edges := by
  classical
  let B := system A pin d
  have h : (Sum.inr (a,c) : AuxEdge E T d)∈bag B old := pieces.symm ▸ (class_inr R c c a).mpr rfl
  obtain ⟨j,hj,_⟩ := (owner B old (pieces.symm ▸ (classEdges (T:=T) R c).nodup) _).mp h
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp (survived (old.get j) (List.get_mem old j))
  intro i hi c' hb
  have same := only i k _ hi (hk.symm ▸ hj)
  subst i
  rw [hk] at hb
  have belongs : (Sum.inr (b,c') : AuxEdge E T d)∈classEdges R c := by
    change Sum.inr (b,c')∈(classEdges (T:=T) R c).val
    rw [←pieces]
    exact Multiset.mem_of_le (entry Circuit.edges old (List.get_mem old j)) hb
  obtain rfl := (class_inr R c c' b).mp belongs
  exact different (apart _ (List.get_mem old j) _ _ hj hb)

end Overfull.BoundaryAugment
