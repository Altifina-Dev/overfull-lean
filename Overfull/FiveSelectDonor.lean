import Overfull.FiveCircuitInventory

/-! A donor chosen in the complete crossing graph adds at most one
original colour class to the selected inventory. All retained classes
outside the marked repair and this one donor remain intact. -/

namespace Overfull.FiveInventory

open Finset ContractCircuit
open scoped Classical
open private entry from Overfull.FourContract
open private route_length from Overfull.ColorCircuits

variable {V P E C : Type} [Fintype C] [DecidableEq C] (A : System V P E)

theorem selected_surgery (M keep : Finset C) (row : C→Multiset E) (name : E→C)
    (repair : List (Circuit A)) (res : Finset E) (groups : C→List (Circuit A))
    (fixed : bag A repair+res.val=∑ c∈M,row c)
    (pieces : ∀ c∉M,bag A (groups c)=row c)
    (named : ∀ c e,e∈row c → name e=c)
    (donor : res=∅ ∨ ∃ circuit ∈ repair++rows A (univ\M) groups,
      HasDecomposition A (res.val+circuit.edges)) :
    ∃ (Q lost : Finset C) (cs : List (Circuit A)),
      M∪keep⊆Q ∧ (Q \ (M∪keep)).card≤1 ∧ lost.card≤1 ∧
        bag A cs=∑ c∈Q,row c ∧ ∀ c∈keep \ (M∪lost),∀ t∈groups c,t∈cs := by
  classical
  let K := M∪keep
  have small (q : C) : ((insert q K)\K).card≤1 := by
    have sub : insert q K\K⊆{q} := by
      intro i hi
      rcases mem_insert.mp (mem_sdiff.mp hi).1 with eq|inside
      · simpa using eq
      exact ((mem_sdiff.mp hi).2 inside).elim
    simpa using card_le_card sub
  have whole (Q : Finset C) (inc : M⊆Q) :=
    regroup A Q M inc row repair res groups fixed (fun c hc=>pieces c (mem_sdiff.mp hc).2)
  have has (Q : Finset C) (c : C) (hc : c∈Q\M) {t : Circuit A} (ht : t∈groups c) :
      t∈repair++rows A (Q\M) groups :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,by simpa using hc,ht⟩)
  have color {c : C} (cm : c∉M) {t : Circuit A} (hc : t∈groups c) {e : E} (he : e∈t.edges) : name e=c := by
    exact named c e (pieces c cm ▸ Multiset.mem_of_le (entry Circuit.edges _ hc) he)
  rcases donor with empty|⟨D,member,works⟩
  · refine ⟨K,∅,repair++rows A (K\M) groups,Subset.rfl,by simp [K],by simp,?_,?_⟩
    · simpa [empty] using whole K subset_union_left
    · intro c hc t ht
      exact has K c (mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp hc).1,
        fun h=>(mem_sdiff.mp hc).2 (mem_union_left _ h)⟩) ht
  · have edge : ∃ e,e∈D.edges := by
      apply Multiset.card_pos_iff_exists_mem.mp
      have eq := route_length A D.walk
      omega
    obtain ⟨e,edge⟩ := edge
    let q := name e
    let Q := insert q K
    have inc : M⊆Q := fun c hc=>mem_insert_of_mem (mem_union_left _ hc)
    have inList : D∈repair++rows A (Q\M) groups := by
      rcases List.mem_append.mp member with yes|yes
      · exact List.mem_append_left _ yes
      · obtain ⟨c,active,old⟩ := List.mem_flatMap.mp yes
        have step : c∈univ\M := by simpa using active
        have eq : q=c := color (mem_sdiff.mp step).2 old edge
        exact has Q c (mem_sdiff.mpr ⟨eq ▸ mem_insert_self ..,(mem_sdiff.mp step).2⟩) old
    obtain ⟨cs,all,rest⟩ := replace_one A (repair++rows A (Q\M) groups) D inList res works
    refine ⟨Q,{q},cs,subset_insert ..,small q,by simp,all.trans (whole Q inc),?_⟩
    intro c hc t ht
    obtain ⟨ck,outside⟩ := mem_sdiff.mp hc
    have cm : c∉M := fun h=>outside (mem_union_left _ h)
    have cq : c≠q := fun h=>outside (mem_union_right _ (mem_singleton.mpr h))
    refine rest t (has Q c (mem_sdiff.mpr ⟨mem_insert_of_mem (mem_union_right _ ck),cm⟩) ht) ?_
    rintro rfl
    exact cq (color cm ht edge).symm

end Overfull.FiveInventory
