import Overfull.FivePreparedDonor
import Overfull.FiveSelectDonor
import Overfull.FiveFinalBanks
import Overfull.FiveProtectedCounts

/-! The entire selected repair and provenance count, including the
positive-type donor and the optional extra zero-type donor. -/

namespace Overfull.BoundaryAugment

open Finset ContractCircuit ColorCircuits FiveActual FiveCorners FiveInventory
open scoped Classical

variable {P E T : Type} [Fintype T] [Fintype E] {d : ℕ} (A : System L P E) (pin : T→Bool→L)

theorem complete_inventory (tag : E→Fin d) (R keep : Finset (Fin d)) (sub : keep⊆R)
    (a b : Fin d) (ab : a≠b) (aR : a∉R) (bR : b∉R)
    (matching : ∀ c,Matching A (realClass univ tag c))
    (noLoops : ∀ e,(A.left e).1≠(A.right e).1) (different : ∀ t,pin t false≠pin t true)
    (good : ∀ c,c≠a → c≠b → ∀ s,
      (RepairClasses.cut A (realClass univ tag c).val s).card%2=(splitTypes pin s).card%2)
    (even : EvenCuts (system A pin d) (full (T:=T) d (univ : Finset E).val))
    (adm : Admissible (system A pin d) (full (T:=T) d (univ : Finset E).val))
    (recorded : ∀ c∈keep,∃ gs : List (Circuit (system A pin d)),
      bag (system A pin d) gs=(classEdges (T:=T) (realClass univ tag c) c).val ∧
      ∀ C∈gs,∀ u v : T,(.inr (u,c) : AuxEdge E T d)∈C.edges → (.inr (v,c) : AuxEdge E T d)∈C.edges → u=v)
    (bound : ℕ) (degree : ∀ p,(((univ.filter (fun e=>tag e∈keep)).map
      (Function.Embedding.inl : E ↪ AuxEdge E T d)).filter (Hits (system A pin d) p)).card≤bound)
    (room : 20*bound+31<keep.card)
    (zero : IsEmpty T → ∀ {F : Finset (AuxEdge E T d)} (_ex : Exceptional (system A pin d) F)
      (cs : List (Circuit (system A pin d))),bag (system A pin d) cs+F.val=(inventory (T:=T) (d:=d) (univ : Finset E)).val →
      ∃ D∈cs,HasDecomposition (system A pin d) (F.val+D.edges)) :
    ∃ (Q removed : Finset (Fin d)) (cs : List (Circuit (system A pin d))),
      a∈Q ∧ b∈Q ∧ keep⊆Q ∧ (Q\R).card≤33 ∧ removed.card≤31 ∧
      bag (system A pin d) cs=∑ c∈Q,(classEdges (T:=T) (realClass univ tag c) c).val ∧
      ∀ c∈keep\removed,∀ u v : T,u≠v → ∀ i : Fin cs.length,
        (.inr (u,c) : AuxEdge E T d)∈(cs.get i).edges → ∀ j : Fin d,(.inr (v,j) : AuxEdge E T d)∉(cs.get i).edges := by
  classical
  let B := system A pin d
  let row (c : Fin d) := (classEdges (T:=T) (realClass univ tag c) c).val
  obtain ⟨M,repair,res,aM,bM,m32,fixed,alternative⟩ :=
    repair_crossings A pin univ tag a b ab matching (fun e _=>noLoops e) different good even adm
  have group (c : Fin d) : ∃ gs : List (Circuit B),
      (c∉M → bag B gs=row c) ∧ (c∈keep → ∀ C∈gs,∀ u v : T,
      (.inr (u,c) : AuxEdge E T d)∈C.edges → (.inr (v,c) : AuxEdge E T d)∈C.edges → u=v) := by
    by_cases used : c∈keep
    · obtain ⟨gs,eq,parts⟩ := recorded c used
      exact ⟨gs,fun _=>eq,fun _=>parts⟩
    by_cases taken : c∈M
    · exact ⟨[],fun h=>(h taken).elim,fun h=>(used h).elim⟩
    · obtain ⟨gs,h⟩ := class_circuits A pin (by simp) (realClass univ tag c) c (matching c)
          (fun e _=>noLoops e) different (good c (by rintro rfl;exact taken aM) (by rintro rfl;exact taken bM))
      exact ⟨gs,fun _=>h,fun h=>(used h).elim⟩
  choose gs native pure using group
  have nameRow (c : Fin d) (e) (h : e∈row c) : originalColor tag e=c := by
    change e∈classEdges (T:=T) (realClass univ tag c) c at h
    rw [class_fiber] at h
    exact (mem_filter.mp h).2
  let all := repair++rows B (univ\M) gs
  have allE : bag B all+res.val=(inventory (T:=T) (d:=d) (univ : Finset E)).val :=
    (regroup B univ M (subset_univ _) row repair res gs fixed (fun c hc=>native c (mem_sdiff.mp hc).2)).trans
      (class_partition univ tag)
  have choice : res=∅ ∨ ∃ C∈all,HasDecomposition B (res.val+C.edges) := by
    rcases alternative with none|hasException
    · exact Or.inl none
    apply Or.inr
    let ex := Classical.choice hasException
    rcases isEmpty_or_nonempty T with empty|occupied
    · exact zero empty ex all allE
    let t : T := Classical.choice occupied
    have contains (e) (he : e∈res) : originalColor tag e∈M := by
      have h : e∈∑ c∈M,row c := fixed ▸ Multiset.mem_add.mpr (Or.inr he)
      rw [show (∑ c∈M,row c)=(chosen (T:=T) univ tag M).val from sum_rows univ tag M] at h
      exact (mem_filter.mp h).2
    have safe := selection_counts R keep M ∅ (M∪keep) a b ab aM bM aR bR sub m32 (by simp) Subset.rfl (by simp)
    have lost : (keep∩M).card≤31 := by simpa using safe.2.2
    have total := card_sdiff_add_card_inter keep M
    obtain ⟨c,ret,D,old,works⟩ := recorded_donor A pin M keep (realClass univ tag) tag t
      (univ.filter (fun e=>tag e∈keep)) gs ex (fun _ _ h=>(mem_filter.mp h).2) contains
      (fun c hc=>native c (mem_sdiff.mp hc).2) (fun c hc C h u=>pure c (mem_sdiff.mp hc).1 C h t u)
      (fun c hc e he=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.symm ▸ (mem_sdiff.mp hc).1⟩)
      noLoops different bound degree (by omega)
    have selected : c∈(univ : Finset (Fin d))\M := mem_sdiff.mpr ⟨mem_univ c,(mem_sdiff.mp ret).2⟩
    exact ⟨D,List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,mem_toList.mpr selected,old⟩),works⟩
  obtain ⟨Q,additional,cs,inc,extra,few,final,survived⟩ := selected_surgery B M keep row (originalColor tag)
    repair res gs fixed native nameRow choice
  obtain ⟨_,boundQ,missing⟩ := selection_counts R keep M additional Q a b ab aM bM aR bR sub m32 few inc extra
  have unique := (final_owners A pin univ tag Q cs final).1
  refine ⟨Q,keep∩(M∪additional),cs,inc (mem_union_left _ aM),inc (mem_union_left _ bM),subset_union_right.trans inc,
    boundQ,missing,final,?_⟩
  intro c hc u v ne
  obtain ⟨inKeep,notLost⟩ := mem_sdiff.mp hc
  have live : c∈keep \ (M∪additional) := mem_sdiff.mpr ⟨inKeep,fun bad=>notLost (mem_inter.mpr ⟨inKeep,bad⟩)⟩
  exact intact_final A pin c u v ne (realClass univ tag c) (gs c) cs
    (native c (fun h=>(mem_sdiff.mp live).2 (mem_union_left _ h))) (pure c inKeep) (survived c live) unique

end Overfull.BoundaryAugment
