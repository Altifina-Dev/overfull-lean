import Overfull.FivePairCharts
import Overfull.FiveClosePair

/-! The pre-pairing family is thinned by at most a factor three.
All retained augmented classes come with actual circuit lists, and
every circuit of those lists carries at most one auxiliary type. -/

namespace Overfull.BoundaryAugment

open Finset ContractCircuit FiveActual FiveCorners BoundaryCrossing
open scoped Classical

def Kind : Option Bool→Type
  | none => Empty
  | some false => Unit
  | some true => Bool

instance kindFinite (r : Option Bool) : Fintype (Kind r) := by
  rcases r with _|(_|_) <;> dsimp [Kind] <;> infer_instance

variable {V B P E : Type} [Fintype V] [Fintype B] (old : V→Option B) (component : B→L)
  (lab : V→L) (p : B→ℕ)

private theorem odd_criterion (s : Finset E) (A : System L P E)
    (loopless : ∀ e∈s,(A.left e).1≠(A.right e).1)
    (good : ∀ side,(RepairClasses.cut A s.val side).card%2=target old component lab p side%2) (v : L) :
    Odd (s.filter (incident A v)).card ↔ v∈oddLabels old component lab p := by
  classical
  let O := oddLabels old component lab p
  have eq : RepairClasses.cut A s.val (atLabel v)=(s.filter (incident A v)).val := by
    change (s.filter (fun e=>atLabel v (A.left e).1≠atLabel v (A.right e).1)).val=_
    apply congrArg Finset.val
    apply filter_congr; intro e he
    have ne := loopless e he
    by_cases l : (A.left e).1=v <;> by_cases r : (A.right e).1=v
    · exact (ne (l.trans r.symm)).elim
    all_goals simp [atLabel,incident,l,r]
  have parity := (good (atLabel v)).trans (target_odd_count old component lab p _)
  rw [eq] at parity
  have set : O.filter (fun i=>atLabel v i=true)=if v∈O then {v} else ∅ := by
    ext i; by_cases atV : i=v <;> by_cases live : v∈O <;> simp [atLabel,atV,live]
  change (s.filter (incident A v)).card%2=(O.filter _).card%2 at parity
  rw [set] at parity
  rw [Nat.odd_iff]
  change (s.filter (incident A v)).card%2=1 ↔ v∈O
  by_cases isOdd : v∈O
  · exact iff_of_true (by simpa [isOdd] using parity) isOdd
  · have even : (s.filter (incident A v)).card%2=0 := by simpa [isOdd] using parity
    exact iff_of_false (by omega) isOdd

theorem prepare {d : ℕ} (A : System L P E) (rows : Fin d→Finset E) (pool : Finset (Fin d))
    (valid : ∀ c∈pool,Matching A (rows c)) (loopless : ∀ c∈pool,∀ e∈rows c,(A.left e).1≠(A.right e).1)
    (good : ∀ c∈pool,∀ s,(RepairClasses.cut A (rows c).val s).card%2=target old component lab p s%2)
    (count : let O := oddLabels old component lab p; O.card=0 ∨ O.card=2 ∨ O.card=4) :
    ∃ (r : Option Bool) (pair : Kind r × Bool ≃ oddLabels old component lab p) (retained : Finset (Fin d)),
      retained⊆pool ∧ pool.card≤3*retained.card ∧ ∀ c∈retained,
      let pin (t : Kind r) (b : Bool) := (pair (t,b)).val
      ∃ cs : List (Circuit (system A pin d)), (cs.map Circuit.edges).sum=(classEdges (T:=Kind r) (rows c) c).val ∧
        ∀ C∈cs,∀ a b : Kind r,(.inr (a,c) : AuxEdge E (Kind r) d)∈C.edges →
          (.inr (b,c) : AuxEdge E (Kind r) d)∈C.edges → a=b := by
  classical
  let O := oddLabels old component lab p
  have regular {T : Type} [Fintype T] (pair : T×Bool ≃ O) {c : Fin d} (hc : c∈pool) :
      let pin (t : T) (b : Bool) := (pair (t,b)).val
      HasDecomposition (system A pin d) (classEdges (T:=T) (rows c) c).val := by
    intro pin
    apply class_circuits A pin (by simp) _ _ (valid c hc) (loopless c hc)
    · intro t eq
      have impossible := congrArg Prod.snd (pair.injective (Subtype.ext eq))
      cases impossible
    · exact fun s=>(good c hc s).trans (pairs_target old component lab p pair s).symm
  rcases count with no|two|four
  · let pair := noPair O no
    refine ⟨none,pair,pool,Subset.rfl,by omega,?_⟩
    intro c hc pin
    obtain ⟨cs,eq⟩ := regular pair hc
    exact ⟨cs,eq,fun _ _ a=>nomatch a⟩
  · let pair := onePair O two
    refine ⟨some false,pair,pool,Subset.rfl,by omega,?_⟩
    intro c hc pin
    obtain ⟨cs,eq⟩ := regular pair hc
    exact ⟨cs,eq,fun _ _ a b _ _=>by cases a;cases b;rfl⟩
  · change O.card=4 at four
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<O.card)
    obtain ⟨y,hy,keep,sub,large,paths⟩ := common_partner A pool rows O x hx four loopless
      (fun c hc v=>odd_criterion old component lab p (rows c) A (loopless c hc) (good c hc) v)
    obtain ⟨yx,inO⟩ := mem_erase.mp hy
    obtain ⟨pair,lo,hi⟩ := twoPairs O four hx inO yx.symm
    refine ⟨some true,pair,keep,sub,large,?_⟩
    intro c hc pin
    have pc := sub hc
    obtain ⟨cs,eq,separate⟩ := separate_types A (rows c) c pin O x y hx inO yx.symm ⟨lo,hi⟩
      (fun t h=>by have impossible := congrArg Prod.snd (pair.injective (Subtype.ext h)); cases impossible)
      (valid c pc) (loopless c pc) (fun s=>(good c pc s).trans (pairs_target old component lab p pair s).symm)
      (paths c hc)
    refine ⟨cs,eq,?_⟩
    intro C h a b ma mb
    cases a <;> cases b
    · rfl
    · exact (separate C h ⟨ma,mb⟩).elim
    · exact (separate C h ⟨mb,ma⟩).elim
    · rfl

end Overfull.BoundaryAugment
