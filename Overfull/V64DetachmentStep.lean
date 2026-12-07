import Overfull.V64CirculationRounding

/-! The flow network for one detachment step in Lemma 7.2. An incidence
has an old label and group on the source side. Its private bundle, type
and current neighbor give nested classes on the sink side. -/

namespace Overfull.V64.Detachment

open Finset
open scoped Classical

variable {I G L P T N : Type*}

structure Classes (I G L P T N : Type*) where
  groupOf : L → G
  labelOf : I → L
  bundleOf : I → P
  kindOf : P → T
  neighborOf : T → N

abbrev Node (G L P T N : Type*) := Unit ⊕ G ⊕ L ⊕ P ⊕ T ⊕ N ⊕ Unit
abbrev Arc (I G L P T N : Type*) := G ⊕ L ⊕ I ⊕ P ⊕ T ⊕ N ⊕ Unit

abbrev source (x : Unit) : Node G L P T N := .inl x
abbrev group (x : G) : Node G L P T N := .inr (.inl x)
abbrev label (x : L) : Node G L P T N := .inr (.inr (.inl x))
abbrev bundle (x : P) : Node G L P T N := .inr (.inr (.inr (.inl x)))
abbrev kind (x : T) : Node G L P T N := .inr (.inr (.inr (.inr (.inl x))))
abbrev neighbor (x : N) : Node G L P T N := .inr (.inr (.inr (.inr (.inr (.inl x)))))
abbrev sink (x : Unit) : Node G L P T N := .inr (.inr (.inr (.inr (.inr (.inr x)))))

@[match_pattern] abbrev groupArc (x : G) : Arc I G L P T N := .inl x
@[match_pattern] abbrev labelArc (x : L) : Arc I G L P T N := .inr (.inl x)
@[match_pattern] abbrev itemArc (x : I) : Arc I G L P T N := .inr (.inr (.inl x))
@[match_pattern] abbrev bundleArc (x : P) : Arc I G L P T N := .inr (.inr (.inr (.inl x)))
@[match_pattern] abbrev kindArc (x : T) : Arc I G L P T N := .inr (.inr (.inr (.inr (.inl x))))
@[match_pattern] abbrev neighborArc (x : N) : Arc I G L P T N := .inr (.inr (.inr (.inr (.inr (.inl x)))))
@[match_pattern] abbrev returnArc (x : Unit) : Arc I G L P T N := .inr (.inr (.inr (.inr (.inr (.inr x)))))

variable (q : Classes I G L P T N)

def tail : Arc I G L P T N → Node G L P T N
  | groupArc _ => source ()
  | labelArc l => group (q.groupOf l)
  | itemArc i => label (q.labelOf i)
  | bundleArc p => bundle p
  | kindArc t => kind t
  | neighborArc n => neighbor n
  | returnArc _ => sink ()

def head : Arc I G L P T N → Node G L P T N
  | groupArc g => group g
  | labelArc l => label l
  | itemArc i => bundle (q.bundleOf i)
  | bundleArc p => kind (q.kindOf p)
  | kindArc t => neighbor (q.neighborOf t)
  | neighborArc _ => sink ()
  | returnArc _ => source ()

def network : Multigraph (Node G L P T N) (Arc I G L P T N) where
  ends e := (tail q e, head q e)
  loopless := by rintro (g|l|i|p|t|n|u) <;> simp [tail,head]

variable [Fintype I] [Fintype G] [Fintype L] [Fintype P] [Fintype T] [Fintype N]
variable [DecidableEq G] [DecidableEq L] [DecidableEq P] [DecidableEq T] [DecidableEq N]

def agg {X Y R : Type*} [Fintype X] [DecidableEq Y] [AddCommMonoid R]
    (key : X → Y) (w : X → R) (y : Y) : R := ∑ x, if key x = y then w x else 0

private theorem agg_total {X Y R : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] [AddCommMonoid R]
    (key : X → Y) (w : X → R) : ∑ y, agg key w y = ∑ x, w x := by
  unfold agg
  rw [sum_comm]
  simp

/-- Each arc carries the total weight of the incidences routed through it. -/
def flow {R : Type*} [AddCommMonoid R] (w : I → R) : Arc I G L P T N → R
  | groupArc g => agg q.groupOf (agg q.labelOf w) g
  | labelArc l => agg q.labelOf w l
  | itemArc i => w i
  | bundleArc p => agg q.bundleOf w p
  | kindArc t => agg q.kindOf (agg q.bundleOf w) t
  | neighborArc n => agg q.neighborOf (agg q.kindOf (agg q.bundleOf w)) n
  | returnArc _ => ∑ i, w i

def balanced {R : Type*} [AddCommMonoid R] (f : Arc I G L P T N → R) : Prop :=
  ∀ v, agg (head q) f v = agg (tail q) f v

private theorem flow_balanced {R : Type*} [AddCommMonoid R] (w : I → R) :
    balanced q (flow q w) := by
  rintro (u|g|l|p|t|n|u)
  all_goals simp [agg,flow,head,tail,Fintype.sum_sum_type,source,group,label,bundle,kind,neighbor,sink]

  · change _ = ∑ g, agg q.groupOf (agg q.labelOf w) g
    simp only [agg_total]
  · change (∑ n, agg q.neighborOf (agg q.kindOf (agg q.bundleOf w)) n) = _
    simp only [agg_total]

private theorem flow_unique {R : Type*} [AddCommMonoid R]
    (f : Arc I G L P T N → R) (balance : balanced q f) :
    f = flow q (fun i => f (itemArc i)) := by
  have grp (g : G) : f (groupArc g) = agg q.groupOf (fun l => f (labelArc l)) g := by
    simpa [agg,head,tail,Fintype.sum_sum_type,group,groupArc,labelArc] using balance (group g)
  have lab (l : L) : f (labelArc l) = agg q.labelOf (fun i => f (itemArc i)) l := by
    simpa [agg,head,tail,Fintype.sum_sum_type,label,labelArc,itemArc] using balance (label l)
  have bun (p : P) : f (bundleArc p) = agg q.bundleOf (fun i => f (itemArc i)) p := by
    simpa [agg,head,tail,Fintype.sum_sum_type,bundle,bundleArc,itemArc] using (balance (bundle p)).symm
  have kinds (t : T) : f (kindArc t) = agg q.kindOf (fun p => f (bundleArc p)) t := by
    simpa [agg,head,tail,Fintype.sum_sum_type,kind,kindArc,bundleArc] using (balance (kind t)).symm
  have neighbors (n : N) : f (neighborArc n) = agg q.neighborOf (fun t => f (kindArc t)) n := by
    simpa [agg,head,tail,Fintype.sum_sum_type,neighbor,neighborArc,kindArc] using (balance (neighbor n)).symm
  have total : f (returnArc ()) = ∑ g, f (groupArc g) := by
    simpa [agg,head,tail,Fintype.sum_sum_type,source,groupArc,returnArc] using balance (source ())
  funext e
  rcases e with g|l|i|p|t|n|u
  · exact (grp g).trans (by simp_rw [lab]; rfl)
  · exact lab l
  · rfl
  · exact bun p
  · exact (kinds t).trans (by simp_rw [bun]; rfl)
  · exact (neighbors n).trans (by simp_rw [kinds,bun]; rfl)
  · cases u
    rw [total]
    simp_rw [grp,lab]
    simp only [agg_total,flow]

omit [DecidableEq G] [DecidableEq L] [DecidableEq P] [DecidableEq T] [DecidableEq N] in
private theorem conservation {f : Arc I G L P T N → ℝ} (v : Node G L P T N) :
    CirculationRounding.divergence (network q) f v = agg (head q) f v - agg (tail q) f v := by
  unfold CirculationRounding.divergence agg
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases a : head q i = v <;> by_cases b : tail q i = v <;>
    simp [CirculationRounding.incidence,network,a,b]

private theorem agg_cast {X Y : Type*} [Fintype X] [DecidableEq Y] (key : X → Y) (w : X → ℤ) (y : Y) :
    agg key (fun i => (w i : ℝ)) y = ((agg key w y : ℤ) : ℝ) := by
  unfold agg
  push_cast
  apply sum_congr rfl
  intro i _
  by_cases h : key i = y <;> simp [h]

/-- Choose actual incidences. At both ends of the network, every count
rounds simultaneously to within its floor and ceiling, including the total. -/
theorem select_incidences (k : ℕ) (hk : 0 < k) :
    ∃ S : Finset I, let input := flow q (fun _ => 1/(k:ℝ))
      let output := flow q (fun i => if i ∈ S then (1:ℤ) else 0)
      ∀ e, ⌊input e⌋ ≤ output e ∧ output e ≤ ⌈input e⌉ := by
  classical
  let input := flow q (fun _ => 1/(k:ℝ))
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have one : (1:ℝ) ≤ k := by exact_mod_cast hk
  have realFlow (v : Node G L P T N) : CirculationRounding.divergence (network q) input v = 0 := by
    rw [conservation, flow_balanced q _ v,sub_self]
  obtain ⟨f,box,zero⟩ := CirculationRounding.round_circulation (network q) input realFlow
  have bal : balanced q f := by
    intro v
    have realZero : CirculationRounding.divergence (network q) (fun e => f e) v = 0 := by
      change (∑ e, (f e : ℝ)*(CirculationRounding.incidence (network q) e v : ℝ)) = 0
      exact_mod_cast zero v
    rw [conservation,agg_cast,agg_cast,sub_eq_zero] at realZero
    exact_mod_cast realZero
  let S := univ.filter (fun i => f (itemArc i) = 1)
  have select (i : I) : f (itemArc i) = if i ∈ S then 1 else 0 := by
    have h := box (itemArc i)
    change ⌊1/(k:ℝ)⌋ ≤ f (itemArc i) ∧ f (itemArc i) ≤ ⌈1/(k:ℝ)⌉ at h
    have lo : (0:ℤ) ≤ ⌊1/(k:ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
    have hi : ⌈1/(k:ℝ)⌉ ≤ (1:ℤ) := Int.ceil_le.mpr (by simpa using (div_le_one hp).mpr one)
    by_cases pick : f (itemArc i) = 1
    · simp [S,pick]
    · simp [S,pick]; omega
  refine ⟨S,?_⟩
  intro input' output e
  have eq := congrFun (flow_unique q f bal) e
  simp_rw [select] at eq
  change ⌊input e⌋ ≤ flow q _ e ∧ flow q _ e ≤ ⌈input e⌉
  rw [← eq]
  exact box e

end Overfull.V64.Detachment
