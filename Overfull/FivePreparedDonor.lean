import Overfull.FiveCleanDonor
import Overfull.FiveMatchAugment
import Overfull.FiveCircuitInventory

/-! A positive auxiliary type supplies an actual donor from an intact
retained colour class, using just its named auxiliary edge. -/

namespace Overfull.BoundaryAugment

open Finset ContractCircuit ColorCircuits FiveActual FiveCorners
open scoped Classical
open private entry from Overfull.FourContract

variable {P E T : Type} [Fintype T] {d : ℕ} (A : System L P E) (pin : T→Bool→L)

theorem recorded_donor (M kept : Finset (Fin d)) (rows : Fin d→Finset E) (tag : E→Fin d)
    (t : T) (real : Finset E) (groups : Fin d→List (Circuit (system A pin d)))
    {res : Finset (AuxEdge E T d)} (X : Exceptional (system A pin d) res)
    (named : ∀ c e,e∈rows c → tag e=c)
    (taken : ∀ e∈res,originalColor tag e∈M)
    (native : ∀ c∈kept\M,FiveInventory.bag (system A pin d) (groups c)=(classEdges (T:=T) (rows c) c).val)
    (distinctTypes : ∀ c∈kept\M,∀ C∈groups c,∀ u, (.inr (t,c) : AuxEdge E T d)∈C.edges →
      (.inr (u,c) : AuxEdge E T d)∈C.edges → t=u)
    (physical : ∀ c∈kept\M,rows c⊆real)
    (loopless : ∀ e,(A.left e).1≠(A.right e).1) (different : ∀ t,pin t false≠pin t true)
    (b : ℕ) (degree : ∀ p,((real.map (Function.Embedding.inl : E ↪ AuxEdge E T d)).filter
      (Hits (system A pin d) p)).card≤b) (room : 20*b<(kept\M).card) :
    ∃ c∈kept\M,∃ C∈groups c,HasDecomposition (system A pin d) (res.val+C.edges) := by
  classical
  let B := system A pin d
  let K := kept\M
  have pick (c : K) : ∃ C∈groups c.val,(Sum.inr (t,c.val) : AuxEdge E T d)∈C.edges := by
    have mem : (Sum.inr (t,c.val) : AuxEdge E T d)∈FiveInventory.bag B (groups c.val) := by
      rw [native c.val c.property]
      exact (class_inr (rows c.val) c.val c.val t).mpr rfl
    have nd : (FiveInventory.bag B (groups c.val)).Nodup := by
      rw [native c.val c.property]
      exact (classEdges (T:=T) (rows c.val) c.val).nodup
    obtain ⟨i,hi,_⟩ := (FiveInventory.owner B (groups c) nd _).mp mem
    exact ⟨(groups c).get i,List.get_mem _ i,hi⟩
  choose cs present uses using pick
  have own (c : K) (e : AuxEdge E T d) (mem : e∈(cs c).edges) : e∈classEdges (T:=T) (rows c.val) c.val := by
    change e∈(classEdges (T:=T) (rows c.val) c.val).val
    rw [← native c.val c.property]
    exact Multiset.mem_of_le (entry Circuit.edges _ (present c)) mem
  have color (c : K) (e : AuxEdge E T d) (h : e∈(cs c).edges) : originalColor tag e=c.val := by
    rcases e with e|⟨u,i⟩
    · exact named c.val e ((class_inl (T:=T) (rows c.val) c.val e).mp (own c _ h))
    · exact (class_inr (rows c.val) c.val i u).mp (own c _ h)
  have noLoops (e : AuxEdge E T d) : (B.left e).1≠(B.right e).1 := by
    rcases e with e|⟨u,i⟩
    · exact loopless e
    · exact different u
  have separate (c : K) : Disjoint res.val (cs c).edges := by
    apply Multiset.disjoint_left.mpr
    intro e hr hc
    exact (mem_sdiff.mp c.property).2 (color c e hc ▸ taken e hr)
  have one (c : K) : ∃ aux : AuxEdge E T d,∀ e∈(cs c).edges,
      e∉real.map Function.Embedding.inl → e=aux := by
    refine ⟨.inr (t,c.val),?_⟩
    intro e he notReal
    rcases e with e|⟨u,i⟩
    · exact (notReal (mem_map.mpr ⟨e,physical c.val c.property ((class_inl (T:=T) (rows c.val) c.val e).mp (own c _ he)),rfl⟩)).elim
    · obtain rfl := (class_inr (rows c.val) c.val i u).mp (own c _ he)
      rw [distinctTypes c c.property (cs c) (present c) u (uses c) he]
  obtain ⟨c,works⟩ := X.clean_donor _ cs
    (fun i j e hi hj=>Subtype.ext ((color i e hi).symm.trans (color j e hj)))
    separate (fun e _=>noLoops e) (fun _ e _=>noLoops e) one b degree
    (by rw [Fintype.card_coe]; exact room)
  exact ⟨c.val,c.property,cs c,present c,works⟩

end Overfull.BoundaryAugment
