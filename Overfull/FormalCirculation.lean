import Overfull.CubeRouting
import Overfull.Absorption
import Overfull.BipartiteRequests
import Mathlib.Tactic.Ring
import Mathlib.Logic.Equiv.Fintype

/-! Fixed cube switches for private copies of the two directions of a link
in Section 5.1. -/

namespace Overfull.FormalCirculation

open Finset
open Overfull.Cube

variable {A X : Type*}

private def swapSide {X : Type*} : X ⊕ X → X ⊕ X := Sum.elim Sum.inr Sum.inl

private def wrap (ops : List (X → X)) : List (X ⊕ X → X ⊕ X) :=
  swapSide :: (ops.map (fun t => Sum.map t t) ++ [swapSide])

/-- The coordinate schedule is fixed before the subset of surviving copies. -/
def schedule : (k : ℕ) → List (Point k → Point k)
  | 0 => []
  | k+1 => wrap (schedule k)

theorem schedule_length (k : ℕ) : (schedule k).length = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hw {U : Type} (ops : List (U → U)) : (wrap ops).length=ops.length+2 := by simp [wrap]
    exact (hw (schedule k)).trans (by omega)

theorem schedule_involutive (k : ℕ) (flip : Point k → Point k) (hit : flip ∈ schedule k) :
    Function.Involutive flip := by
  induction k with
  | zero => simp [schedule] at hit
  | succ k ih =>
    have hg {U : Type} (ops : List (U → U)) (all : ∀ t ∈ ops, Function.Involutive t)
        (g : U ⊕ U → U ⊕ U) (hg : g ∈ wrap ops) : Function.Involutive g := by
      simp only [wrap,List.mem_cons,List.mem_append,List.mem_map,List.not_mem_nil,or_false] at hg
      rcases hg with rfl | ⟨t,ht,rfl⟩ | rfl
      · rintro (x | x) <;> rfl
      · rintro (x | x)
        · exact congrArg Sum.inl (all t ht x)
        · exact congrArg Sum.inr (all t ht x)
      · rintro (x | x) <;> rfl
    exact hg (schedule k) ih flip hit

structure Gate [Fintype A] (r : ℕ) (flip : X → X) (x y : X → A → ℕ) : Prop where
  before : ∀ p a, x p a ≤ 1
  after : ∀ p a, y p a ≤ 1
  rowBefore : ∀ p, ∑ a, x p a = r
  rowAfter : ∀ p, ∑ a, y p a = r
  conserve : ∀ p a, x p a+x (flip p) a=y p a+y (flip p) a

def Runs [Fintype A] (r : ℕ) (stages : List (X → X)) (x y : X → A → ℕ) : Prop :=
  ∃ state : ℕ → X → A → ℕ, state 0=x ∧ state stages.length=y ∧
    ∀ i (hi : i<stages.length), Gate r stages[i] (state i) (state (i+1))

private theorem Runs.cons [Fintype A] {r : ℕ} {x y z : X → A → ℕ} {flip : X → X}
    {steps : List (X → X)} (h : Gate r flip x y) (run : Runs r steps y z) :
    Runs r (flip::steps) x z := by
  obtain ⟨s,first,last,g⟩ := run
  let build : ℕ → X → A → ℕ := fun n => n.casesOn x s
  refine ⟨build,rfl,last,?_⟩
  intro i hi
  cases i with
  | zero =>
    change Gate r flip x (s 0)
    rw [first]
    exact h
  | succ i => exact g i (by simpa using hi)

private theorem Runs.snoc [Fintype A] {r : ℕ} {x y z : X → A → ℕ} {flip : X → X}
    {steps : List (X → X)} (run : Runs r steps x y) (h : Gate r flip y z) :
    Runs r (steps++[flip]) x z := by
  obtain ⟨s,first,last,g⟩ := run
  let build (n : ℕ) := if n ≤ steps.length then s n else z
  refine ⟨build,by simp [build,first],by simp [build],?_⟩
  intro i hi
  by_cases small : i < steps.length
  · simpa [build,show i ≤ steps.length by omega,show i+1 ≤ steps.length by omega,
      List.getElem_append_left small] using g i small
  · have eq : i=steps.length := by simp at hi; omega
    subst i
    simpa [build,last,List.getElem_append_right] using h

private theorem outerGate [Fintype A] {k r : ℕ} {x y : Layout (k+1) A} (e : Exchange r x y) :
    Gate r swapSide x y := by
  refine ⟨e.before.one,e.after.one,e.before.row,e.after.row,?_⟩
  rintro (p | p) a
  · exact e.conserved p a
  · simpa only [swapSide,Sum.elim_inr,Nat.add_comm] using e.conserved p a

/-- Each cube routing has states at every time of the predetermined schedule.
The equalities hold per label before the query is reduced to active copies. -/
theorem timeline [Fintype A] {k r : ℕ} {x y : Layout k A} (route : Routing r k x y) :
    Runs r (schedule k) x y := by
  induction route with
  | stop x _ => exact ⟨fun _ => x,rfl,rfl,fun i h => by simp [schedule] at h⟩
  | @step k x y l₀ l₁ r₀ r₁ first left right last il ir =>
    obtain ⟨s,fi,la,gl⟩ := il
    obtain ⟨t,fi',la',gr⟩ := ir
    have inner : Runs r ((schedule k).map (fun f => Sum.map f f)) (join l₀ r₀) (join l₁ r₁) := by
      refine ⟨fun n => Sum.elim (s n) (t n),congrArg₂ Sum.elim fi fi',?_,?_⟩
      · rw [List.length_map]
        exact congrArg₂ Sum.elim la la'
      intro i hi
      have hi' : i < (schedule k).length := by simpa using hi
      have a := gl i hi'
      have b := gr i hi'
      constructor
      · rintro (p | p) <;> first | exact a.before p | exact b.before p
      · rintro (p | p) <;> first | exact a.after p | exact b.after p
      · rintro (p | p) <;> first | exact a.rowBefore p | exact b.rowBefore p
      · rintro (p | p) <;> first | exact a.rowAfter p | exact b.rowAfter p
      · rintro (p | p) z
        · simpa [join] using a.conserve p z
        · simpa [join] using b.conserve p z
    exact Runs.cons (outerGate first) (Runs.snoc inner (outerGate last))

/-- A single step moves live copies by a permutation of cube points. -/
theorem Gate.active_permutation {flip : X → X} {x y : X → Bool → ℕ} (g : Gate 1 flip x y)
    (inv : Function.Involutive flip) : ∃ perm : Equiv.Perm X,
      (∀ p, perm p=p ∨ perm p=flip p) ∧ ∀ p, y (perm p) true = x p true := by
  classical
  let move (p : X) := if x p true = y p true then p else flip p
  have opposite (p : X) : x (flip p) true=y (flip p) true ↔ x p true=y p true := by
    have h := g.conserve p true
    omega
  have again : Function.Involutive move := by
    intro p
    by_cases hp : x p true=y p true
    · simp [move,hp]
    · have other := mt (opposite p).mp hp
      simp [move,hp,other,inv p]
  refine ⟨again.toPerm move,?_,?_⟩
  · intro p
    by_cases hp : x p true=y p true <;> simp [Function.Involutive.toPerm,move,hp]
  · intro p
    by_cases hp : x p true=y p true
    · simp [Function.Involutive.toPerm,move,hp]
    · change y (if x p true = y p true then p else flip p) true = x p true
      suffices y (flip p) true = x p true by simpa [hp] using this
      have h := g.conserve p true
      have h1 := g.before p true
      have h2 := g.after p true
      have h3 := g.before (flip p) true
      have h4 := g.after (flip p) true
      omega

/-- Active subsets of equal size are routed through the same prescribed
layers for every query. At each time the chosen permutation is a disjoint
union of stays and exchanges on the current coordinate. -/
theorem route_active (k : ℕ) (input output : Finset (Point k)) (eq : input.card=output.card) :
    ∃ live : ℕ → Point k → Prop,
      (∀ p, live 0 p ↔ p ∈ input) ∧ (∀ p, live (schedule k).length p ↔ p ∈ output) ∧
      ∀ t : Fin (schedule k).length, ∃ perm : Equiv.Perm (Point k),
        (∀ p, perm p=p ∨ perm p=(schedule k)[t.val] p) ∧
        ∀ p, live (t.val+1) (perm p) ↔ live t.val p := by
  classical
  let label (S : Finset (Point k)) (p : Point k) : Bool := decide (p ∈ S)
  let colors (S : Finset (Point k)) (p : Point k) : Finset Bool := {label S p}
  have same (b : Bool) : (univ.filter (fun p => b ∈ colors input p)).card =
      (univ.filter (fun p => b ∈ colors output p)).card := by
    cases b
    · have full (S : Finset (Point k)) : univ.filter (fun p => false ∈ colors S p) = Sᶜ := by
        ext p
        simp [colors,label]
      rw [full,full,card_compl,card_compl,eq]
    · have full (S : Finset (Point k)) : univ.filter (fun p => true ∈ colors S p) = S := by
        ext p
        simp [colors,label]
      rw [full,full,eq]
  have run := timeline (route_sets 1 k (colors input) (colors output) (fun _ => card_singleton _)
    (fun _ => card_singleton _) same)
  obtain ⟨s,first,last,steps⟩ := run
  refine ⟨fun t p => s t p true=1,?_,?_,?_⟩
  · intro p
    change s 0 p true = 1 ↔ p ∈ input
    rw [first]
    simp [colors,label]
  · intro p
    change s (schedule k).length p true = 1 ↔ p ∈ output
    rw [last]
    simp [colors,label]
  · intro t
    have gate := steps t.val t.isLt
    obtain ⟨perm,allowed,live⟩ := gate.active_permutation
      (schedule_involutive k _ (List.getElem_mem t.isLt))
    exact ⟨perm,allowed,fun p => Iff.of_eq (congrArg (fun v : ℕ => v=1) (live p))⟩

/-- A transition tile pairs a forward arc copy with a backward copy at the
next time. At an inactive intermediate position the local tile pairs the two
copies at that position instead. -/
inductive Digon (n : ℕ) (X : Type*) where
  | transition (t : Fin (n+1)) (p : X) (cross : Bool)
  | localPair (t : Fin n) (p : X)
  deriving DecidableEq

private def digonEquiv (n : ℕ) (X : Type*) :
    ((Fin (n+1) × X) × Bool) ⊕ (Fin n × X) ≃ Digon n X where
  toFun
    | .inl ((t,p),b) => .transition t p b
    | .inr (t,p) => .localPair t p
  invFun
    | .transition t p b => .inl ((t,p),b)
    | .localPair t p => .inr (t,p)
  left_inv := by rintro (⟨⟨t,p⟩,b⟩ | ⟨t,p⟩) <;> rfl
  right_inv := by rintro (⟨u,v,b⟩ | ⟨u,v⟩) <;> rfl

instance [Fintype X] : Fintype (Digon n X) := Fintype.ofEquiv _ (digonEquiv n X)

abbrev Slot (n : ℕ) (X : Type*) := (Fin (n+1) × X) ⊕ (Fin (n+1) × X)

def target (flip : Fin (n+1) → X → X) (t : Fin (n+1)) (p : X) (b : Bool) : X :=
  if b then flip t p else p

def Digon.forward : Digon n X → Fin (n+1) × X
  | .transition t p _ => (t,p)
  | .localPair t p => (t.succ,p)

def Digon.backward (flip : Fin (n+1) → X → X) : Digon n X → Fin (n+1) × X
  | .transition t p b => (t,target flip t p b)
  | .localPair t p => (t.castSucc,p)

def Digon.ports (flip : Fin (n+1) → X → X) (a : Digon n X) : Set (Slot n X)
  | .inl u => a.forward=u
  | .inr v => a.backward flip=v

def remaining (n : ℕ) (input output : Set X) : Set (Slot n X)
  | .inl (t,p) => 0<t.val ∨ p ∈ input
  | .inr (t,p) => t.val<n ∨ p ∈ output

/-- Use the supplied stage permutations to choose an exact digon cover.
Both kinds of intermediate slot are always covered, including positions
through which no active copy passes. -/
theorem digon_cover (n : ℕ) (flip : Fin (n+1) → X → X) (live : ℕ → X → Prop)
    (input output : Set X) (first : ∀ p, live 0 p ↔ p ∈ input)
    (last : ∀ p, live (n+1) p ↔ p ∈ output)
    (perm : Fin (n+1) → Equiv.Perm X) (allowed : ∀ t p, perm t p=p ∨ perm t p=flip t p)
    (along : ∀ t p, live (t.val+1) (perm t p) ↔ live t.val p) :
    ∃ use : Digon n X → Prop, ExactCover (Digon.ports flip) use (remaining n input output) := by
  classical
  let choice (t : Fin (n+1)) (p : X) : Bool := decide (perm t p ≠ p)
  have step (t : Fin (n+1)) (p : X) : target flip t p (choice t p)=perm t p := by
    rcases allowed t p with h | h
    · simp [target,choice,h]
    · by_cases eq : perm t p=p
      · simp [target,choice,eq]
      · simp [target,choice,eq,h.symm]
  let use : Digon n X → Prop
    | .transition t p b => live t.val p ∧ b=choice t p
    | .localPair t p => ¬live (t.val+1) p
  refine ⟨use,?_,?_⟩
  · intro a ha s hit
    cases a with
    | transition t p b =>
      obtain ⟨livep,rfl⟩ := ha
      cases s with
      | inl z =>
        obtain rfl : (t,p)=z := hit
        change 0<t.val ∨ p ∈ input
        by_cases h : t.val=0
        · exact Or.inr ((first p).mp (h ▸ livep))
        · exact Or.inl (by omega)
      | inr z =>
        obtain rfl : (t,target flip t p (choice t p))=z := hit
        change t.val<n ∨ target flip t p (choice t p) ∈ output
        rw [step]
        by_cases h : t.val=n
        · exact Or.inr ((last _).mp (h ▸ (along t p).mpr livep))
        · exact Or.inl (by have := t.isLt; omega)
    | localPair t p =>
      cases s with
      | inl z =>
        obtain rfl : (t.succ,p)=z := hit
        exact Or.inl (Nat.zero_lt_succ _)
      | inr z =>
        obtain rfl : (t.castSucc,p)=z := hit
        exact Or.inl t.isLt
  · have outgoing (t : Fin (n+1)) (p : X) (eligible : 0<t.val ∨ p ∈ input) :
        ∃! a, use a ∧ a.forward=(t,p) := by
      by_cases active : live t.val p
      · refine ⟨.transition t p (choice t p),⟨⟨active,rfl⟩,rfl⟩,?_⟩
        rintro (⟨u,w,b⟩ | ⟨u,w⟩) ⟨used,eq⟩
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact congrArg _ used.2
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact (used active).elim
      · have pos : 0<t.val := by
          rcases eligible with h | h
          · exact h
          · by_contra! bad
            have z : t.val=0 := by omega
            exact active (z ▸ (first p).mpr h)
        let u : Fin n := ⟨t.val-1,by have := t.isLt; omega⟩
        have succ : u.succ=t := Fin.ext (by dsimp [u]; omega)
        refine ⟨.localPair u p,⟨by change ¬live u.succ.val p; rw [succ]; exact active,
          congrArg (fun z => (z,p)) succ⟩,?_⟩
        rintro (⟨v,w,b⟩ | ⟨v,w⟩) ⟨used,eq⟩
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact (active used.1).elim
        · obtain ⟨hv,rfl⟩ := Prod.mk.inj eq
          exact congrArg (fun z => Digon.localPair z _) (Fin.succ_inj.mp (hv.trans succ.symm))
    have incoming (t : Fin (n+1)) (p : X) (eligible : t.val<n ∨ p ∈ output) :
        ∃! a, use a ∧ a.backward flip=(t,p) := by
      by_cases active : live (t.val+1) p
      · let w := (perm t).symm p
        have tgt : target flip t w (choice t w)=p := (step t w).trans ((perm t).apply_symm_apply p)
        have origin : live t.val w := (along t w).mp (by simpa [w] using active)
        refine ⟨.transition t w (choice t w),⟨⟨origin,rfl⟩,congrArg (fun v => (t,v)) tgt⟩,?_⟩
        rintro (⟨u,v,b⟩ | ⟨u,v⟩) ⟨used,eq⟩
        · obtain ⟨rfl,value⟩ := Prod.mk.inj eq
          obtain ⟨_,rfl⟩ := used
          have vw : v=w := (perm _).injective ((step _ _).symm.trans (value.trans tgt.symm) |>.trans (step _ _))
          subst v
          rfl
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact (used active).elim
      · have small : t.val<n := by
          rcases eligible with h | h
          · exact h
          · by_contra! bad
            have z : t.val=n := by have := t.isLt; omega
            exact active (by rw [z]; exact (last p).mpr h)
        let u : Fin n := ⟨t.val,small⟩
        refine ⟨.localPair u p,⟨active,rfl⟩,?_⟩
        rintro (⟨v,w,b⟩ | ⟨v,w⟩) ⟨used,eq⟩
        · obtain ⟨rfl,value⟩ := Prod.mk.inj eq
          obtain ⟨hv,rfl⟩ := used
          have dst := (step _ _).symm.trans value
          exact (active (dst ▸ (along _ w).mpr hv)).elim
        · obtain ⟨hv,rfl⟩ := Prod.mk.inj eq
          have vv : v.val=t.val := congrArg (fun z : Fin (n+1) => z.val) hv
          exact congrArg (fun z => Digon.localPair z _) (Fin.ext vv)
    rintro (⟨t,p⟩ | ⟨t,p⟩) h
    · exact outgoing t p h
    · exact incoming t p h

def lastStage (k : ℕ) := 2*k+1

def cubeFlip (k : ℕ) (t : Fin (lastStage k+1)) : Point (k+1) → Point (k+1) :=
  (schedule (k+1))[t.val]'(by have := t.isLt; rw [schedule_length]; unfold lastStage at *; omega)

/-- The fixed digon list works for every equally large set of unused private
arc copies at the two ends. The query only chooses which listed digons to use. -/
theorem cover_link (k : ℕ) (input output : Finset (Point (k+1))) (same : input.card=output.card) :
    ∃ use, ExactCover (Digon.ports (cubeFlip k)) use
      (remaining (lastStage k) (input : Set _) (output : Set _)) := by
  have len : (schedule (k+1)).length=lastStage k+1 := by rw [schedule_length]; unfold lastStage; omega
  obtain ⟨live,first,last,steps⟩ := route_active _ input output same
  let clock (t : Fin (lastStage k+1)) : Fin (schedule (k+1)).length := ⟨t.val,by rw [len]; exact t.isLt⟩
  choose perm legal path using fun t : Fin (lastStage k+1) => steps (clock t)
  exact digon_cover _ _ live _ _ first (len ▸ last) perm legal path

private def kind : Digon n X → Fin 3
  | .transition _ _ false => 0
  | .transition _ _ true => 1
  | .localPair _ _ => 2

private theorem transition_code {t u : Fin (n+1)} {x y : X} {a b : Bool}
    (h : kind (.transition t x a)=kind (.transition u y b)) : a=b := by
  cases a <;> cases b <;> simp_all [kind]

open scoped Classical in
/-- Every individual forward or backward arc copy belongs to at most three
listed digons, independently of how many queries are made. -/
theorem digon_frequency [Fintype X] (n : ℕ) (flip : Fin (n+1) → X → X)
    (inv : ∀ t, Function.Involutive (flip t)) (s : Slot n X) :
    (univ.filter (fun a : Digon n X => s ∈ a.ports flip)).card ≤ 3 := by
  classical
  have inj (u v : Digon n X) (hu : s ∈ u.ports flip) (hv : s ∈ v.ports flip)
      (same : kind u=kind v) : u=v := by
    cases u with
    | transition t x a =>
      cases v with
      | transition t' x' a' =>
        have bb := transition_code same
        subst a'
        cases s with
        | inl s =>
          have eq : (t,x)=(t',x') := hu.trans hv.symm
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          rfl
        | inr s =>
          have eq : (t,target flip t x a)=(t',target flip t' x' a) := hu.trans hv.symm
          obtain ⟨rfl,value⟩ := Prod.mk.inj eq
          cases a
          · exact congrArg (fun w => Digon.transition _ w false) value
          · exact congrArg (fun w => Digon.transition _ w true) ((inv _).injective value)
      | localPair => cases a <;> simp [kind] at same
    | localPair t x =>
      cases v with
      | transition _ _ a => cases a <;> simp [kind] at same
      | localPair t' x' =>
        cases s with
        | inl s =>
          have eq : (t.succ,x)=(t'.succ,x') := hu.trans hv.symm
          obtain ⟨time,rfl⟩ := Prod.mk.inj eq
          exact congrArg (fun z => Digon.localPair z _) (Fin.succ_inj.mp time)
        | inr s =>
          have eq : (t.castSucc,x)=(t'.castSucc,x') := hu.trans hv.symm
          obtain ⟨time,rfl⟩ := Prod.mk.inj eq
          exact congrArg (fun z => Digon.localPair z _) (Fin.ext (congrArg (fun v : Fin (n+1) => v.val) time))
  let used := univ.filter (fun a : Digon n X => s ∈ a.ports flip)
  have cap : used.card ≤ (univ : Finset (Fin 3)).card := card_le_card_of_injOn kind
    (fun _ _ => mem_univ _) (fun u hu v hv => inj u v (mem_filter.mp hu).2 (mem_filter.mp hv).2)
  simpa using cap

theorem point_card (k : ℕ) : Fintype.card (Point k)=2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Fintype.card (Point k ⊕ Point k)=_
    rw [Fintype.card_sum,ih,pow_succ]
    omega

theorem slot_card (k : ℕ) : Fintype.card (Slot (lastStage k) (Point (k+1))) = 4*(k+1)*2^(k+1) := by
  have card {U : Type} [Fintype U] (n : ℕ) : Fintype.card (Slot n U)=2*(n+1)*Fintype.card U := by
    change Fintype.card ((Fin (n+1) × U) ⊕ (Fin (n+1) × U))=_
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    ring
  rw [card,point_card]
  unfold lastStage
  ring

variable {D L T : Type*}

/-- Physical positions of distinct private copies, with independently sized
cube networks for the individual auxiliary links. -/
abbrev Copies (height : L → ℕ) := (l : L) × Slot (lastStage (height l)) (Point (height l+1))

abbrev Digons (height : L → ℕ) := (l : L) × Digon (lastStage (height l)) (Point (height l+1))

def front (k : ℕ) (p : Point (k+1)) : Slot (lastStage k) (Point (k+1)) := .inl (0,p)

def back (k : ℕ) (p : Point (k+1)) : Slot (lastStage k) (Point (k+1)) := .inr (Fin.last _,p)

def Boundary (k : ℕ) : Slot (lastStage k) (Point (k+1)) → Prop
  | .inl (t,_) => t.val=0
  | .inr (t,_) => t.val=lastStage k

def family (height : L → ℕ) (tri : T → Set (D ⊕ Copies height)) :
    T ⊕ Digons height → Set (D ⊕ Copies height)
  | .inl t => tri t
  | .inr ⟨l,a⟩ => {e | ∃ s ∈ a.ports (cubeFlip (height l)), e=Sum.inr ⟨l,s⟩}

def touched {height : L → ℕ} (tri : T → Set (D ⊕ Copies height)) (use : T → Prop) (e : D ⊕ Copies height) :=
  ∃ t, use t ∧ e ∈ tri t

open scoped Classical in
/-- Finish all links at once, keeping one fixed family for every balanced
query. The triangle choice only has to balance counts on each link: the
digon choices and exact coverage of all added copies are constructed here. -/
theorem finish_links (height : L → ℕ) (tri : T → Set (D ⊕ Copies height))
    (privateCopies : ∀ a b, a ≠ b → Disjoint (tri a) (tri b))
    (boundaryOnly : ∀ a l s, Sum.inr ⟨l,s⟩ ∈ tri a → Boundary (height l) s)
    (J : Set D) (useTri : T → Prop)
    (old : ∀ e, touched tri useTri (.inl e) ↔ e ∈ J)
    (balanced : ∀ l, (univ.filter (fun p => touched tri useTri (.inr ⟨l,front (height l) p⟩))).card =
      (univ.filter (fun p => touched tri useTri (.inr ⟨l,back (height l) p⟩))).card) :
    ∃ active : T ⊕ Digons height → Prop, ExactCover (family height tri) active
      (Sum.elim J (fun _ => True)) := by
  classical
  let inp (l : L) := (univ.filter (fun p => touched tri useTri (.inr ⟨l,front (height l) p⟩)))ᶜ
  let out (l : L) := (univ.filter (fun p => touched tri useTri (.inr ⟨l,back (height l) p⟩)))ᶜ
  have counts (l : L) : (inp l).card=(out l).card := by simp only [inp,out,card_compl,balanced]
  choose use cov using fun l => cover_link (height l) (inp l) (out l) (counts l)
  have exactly (l : L) (s : Slot (lastStage (height l)) (Point (height l+1))) :
      s ∈ remaining _ (inp l : Set _) (out l : Set _) ↔ ¬touched tri useTri (.inr ⟨l,s⟩) := by
    cases s with
    | inl s =>
      obtain ⟨t,p⟩ := s
      change 0<t.val ∨ p ∈ inp l ↔ _
      by_cases cut : t.val=0
      · obtain rfl : t=0 := Fin.ext cut
        simp [inp,front]
        exact not_congr ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
      · have pos : 0<t.val := by omega
        refine ⟨fun _ ⟨a,_,hit⟩ => cut (boundaryOnly a l _ hit),fun _ => Or.inl pos⟩
    | inr s =>
      obtain ⟨t,p⟩ := s
      change t.val<lastStage (height l) ∨ p ∈ out l ↔ _
      by_cases cut : t.val=lastStage (height l)
      · obtain rfl : t=Fin.last _ := Fin.ext cut
        simp [out,back]
        exact not_congr ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
      · have pos : t.val<lastStage (height l) := by have := t.isLt; omega
        refine ⟨fun _ ⟨a,_,hit⟩ => cut (boundaryOnly a l _ hit),fun _ => Or.inl pos⟩
  let chosen : T ⊕ Digons height → Prop := Sum.elim useTri (fun a => use a.1 a.2)
  refine ⟨chosen,?_,?_⟩
  · intro i hi e he
    cases e with
    | inr => trivial
    | inl e =>
      cases i with
      | inl a => exact (old e).mp ⟨a,hi,he⟩
      | inr j =>
        obtain ⟨s,_,eq⟩ := he
        contradiction
  · intro e he
    by_cases filled : touched tri useTri e
    · obtain ⟨a,used,hit⟩ := filled
      refine ⟨.inl a,⟨used,hit⟩,?_⟩
      rintro (b | ⟨l,b⟩) ⟨ub,hb⟩
      · apply congrArg Sum.inl
        by_contra ne
        exact Set.disjoint_left.mp (privateCopies b a ne) hb hit
      · obtain ⟨s,hs,rfl⟩ := hb
        exact ((exactly l s).mp ((cov l).1 b ub hs) ⟨a,used,hit⟩).elim
    · cases e with
      | inl d => exact (filled ((old d).mpr he)).elim
      | inr copy =>
        obtain ⟨l,s⟩ := copy
        obtain ⟨a,⟨used,hit⟩,unique⟩ := (cov l).2 s ((exactly l s).mpr filled)
        refine ⟨.inr ⟨l,a⟩,⟨used,s,hit,rfl⟩,?_⟩
        rintro (b | ⟨l',b⟩) ⟨ub,hb⟩
        · exact (filled ⟨b,ub,hb⟩).elim
        · obtain ⟨s',hs,eq⟩ := hb
          have eq' : (⟨l,s⟩ : Copies height) = ⟨l',s'⟩ := Sum.inr.inj eq
          cases eq'
          exact congrArg (fun z => Sum.inr (Sigma.mk l z)) (unique b ⟨ub,hs⟩)

/-- A triangle through a common new vertex. Its two other arcs are private:
one forward input on the tail link and one backward output on the head link. -/
def fanTriangle (k : ℕ) (tail head : D → L) (address : D → Point (k+1)) (a : D) :
    Set (D ⊕ Copies (fun _ : L => k))
  | .inl e => e=a
  | .inr ⟨l,s⟩ => (l=tail a ∧ s=front k (address a)) ∨ (l=head a ∧ s=back k (address a))

/-- Balance means equal multiplicities at the two ends, allowing a multigraph
to use private arc names for parallel copies. -/
def Balanced [DecidableEq L] (tail head : D → L) (Q : Finset D) : Prop :=
  ∀ l, (Q.filter (fun e => tail e=l)).card=(Q.filter (fun e => head e=l)).card

open scoped Classical in
/-- A fixed family of actual single-hub triangles and link digons covers
every balanced subgraph. This proves the full decomposition quantifier for
a single hub; the separate distributed construction controls its degree. -/
theorem fan_cover (k : ℕ) (tail head : D → L) (address : D ↪ Point (k+1))
    (Q : Finset D) (bal : Balanced tail head Q) :
    ∃ active, ExactCover (family (fun _ : L => k) (fanTriangle k tail head address)) active
      (Sum.elim (Q : Set D) (fun _ => True)) := by
  classical
  let tri := fanTriangle k tail head address
  have dis (a b : D) (ne : a ≠ b) : Disjoint (tri a) (tri b) := by
    apply Set.disjoint_left.mpr
    rintro (e | ⟨l,s⟩) ha hb
    · exact ne ((show e=a from ha).symm.trans hb)
    · rcases ha with ⟨_,h⟩ | ⟨_,h⟩ <;> rcases hb with ⟨_,h'⟩ | ⟨_,h'⟩
      · exact ne (address.injective (congrArg Prod.snd (Sum.inl.inj (h.symm.trans h'))))
      · have hh := h.symm.trans h'; cases hh
      · have hh := h.symm.trans h'; cases hh
      · exact ne (address.injective (congrArg Prod.snd (Sum.inr.inj (h.symm.trans h'))))
  have boundary (a : D) (l : L) (s) (hit : Sum.inr ⟨l,s⟩ ∈ tri a) : Boundary k s := by
    rcases hit with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rfl
  have original (e : D) : touched tri (fun a => a ∈ Q) (.inl e) ↔ e ∈ Q := by
    constructor
    · rintro ⟨a,ha,h⟩
      exact (show e=a from h) ▸ ha
    · exact fun he => ⟨e,he,rfl⟩
  apply finish_links _ tri dis boundary _ _ original
  intro l
  have left : univ.filter (fun p => touched tri (fun a => a ∈ Q) (.inr ⟨l,front k p⟩)) =
      (Q.filter (fun a => tail a=l)).image address := by
    ext p
    constructor
    · intro h
      obtain ⟨a,ha,hit⟩ := (mem_filter.mp h).2
      rcases hit with ⟨hl,eq⟩ | ⟨_,eq⟩
      · exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hl.symm⟩,(congrArg Prod.snd (Sum.inl.inj eq)).symm⟩
      · cases eq
    · intro hp
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      obtain ⟨ha,hl⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_univ _,a,ha,Or.inl ⟨hl.symm,rfl⟩⟩
  have right : univ.filter (fun p => touched tri (fun a => a ∈ Q) (.inr ⟨l,back k p⟩)) =
      (Q.filter (fun a => head a=l)).image address := by
    ext p
    constructor
    · intro h
      obtain ⟨a,ha,hit⟩ := (mem_filter.mp h).2
      rcases hit with ⟨_,eq⟩ | ⟨hl,eq⟩
      · cases eq
      · exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hl.symm⟩,(congrArg Prod.snd (Sum.inr.inj eq)).symm⟩
    · intro hp
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      obtain ⟨ha,hl⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_univ _,a,ha,Or.inr ⟨hl.symm,rfl⟩⟩
  rw [left,right,card_image_of_injective _ address.injective,card_image_of_injective _ address.injective]
  exact bal l

theorem fan_address [Fintype D] : ∃ k, Nonempty (D ↪ Point (k+1)) := by
  classical
  let k := Fintype.card D
  have bound : k ≤ Fintype.card (Point (k+1)) := by
    rw [point_card]
    exact (Nat.le_succ _).trans Nat.lt_two_pow_self.le
  exact ⟨k,⟨(Fintype.equivFin D).toEmbedding.trans
    ((Fin.castLEEmb bound).trans (Fintype.equivFin (Point (k+1))).symm.toEmbedding)⟩⟩

/-- The exchange moves one copy precisely when the 0/1 entry disappears. -/
def loss (x y : X → A → ℕ) (p : X) (a : A) := x p a-y p a

theorem Gate.traffic [Fintype A] {r : ℕ} {flip : X → X} {x y : X → A → ℕ} (g : Gate r flip x y)
    (p : X) : ∑ a, loss x y p a = ∑ a, loss x y (flip p) a := by
  have eq a : x p a + loss x y (flip p) a = y p a + loss x y p a := by
    have h := g.conserve p a
    unfold loss
    omega
  have total := sum_congr (s₁ := univ) rfl (fun a _ => eq a)
  rw [sum_add_distrib,sum_add_distrib,g.rowBefore,g.rowAfter] at total
  omega

structure Moves (k : ℕ) (A : Type*) [Fintype A] (initial final : Point k → A → ℕ) : Prop where
  exists_moves : ∃ crosses : Fin (schedule k).length → Point k → A → ℕ,
    (∀ t p a, crosses t p a ≤ 1) ∧
    (∀ t p, ∑ a, crosses t p a = ∑ a, crosses t ((schedule k)[t.val] p) a) ∧
    ∀ p a, initial p a + ∑ t, crosses t ((schedule k)[t.val] p) a =
      final p a + ∑ t, crosses t p a

private theorem telescope (s inc dec : ℕ → ℕ) (n : ℕ)
    (step : ∀ t<n, s t + inc t = s (t+1) + dec t) :
    s 0+∑ t ∈ range n, inc t = s n+∑ t ∈ range n, dec t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    have a := ih (fun t ht => step t (by omega))
    have b := step n (by omega)
    omega

/-- Integral routed moves provide both independent counts needed by the
triangle construction: equality across each cube link and the prescribed
net change at every point and label. -/
theorem integral_moves [Fintype A] (k r : ℕ) (x y : Layout k A) (hx : Valid r x) (hy : Valid r y)
    (totals : ∀ a, ∑ p, x p a=∑ p, y p a) : Moves k A x y := by
  classical
  obtain ⟨s,first,last,gs⟩ := timeline (route r k x y hx hy totals)
  let m (t : Fin (schedule k).length) := loss (s t.val) (s (t.val+1))
  refine ⟨m,fun t p a => (Nat.sub_le _ _).trans ((gs t.val t.isLt).before p a),
    fun t p => (gs t.val t.isLt).traffic p,?_⟩
  intro p a
  let inc (t : ℕ) := if ht : t<(schedule k).length then m ⟨t,ht⟩ ((schedule k)[t] p) a else 0
  let dec (t : ℕ) := loss (s t) (s (t+1)) p a
  have step (t : ℕ) (ht : t<(schedule k).length) : s t p a + inc t = s (t+1) p a + dec t := by
    have h := (gs t ht).conserve p a
    simp only [inc,ht,↓reduceDIte,m,dec,loss]
    omega
  have all := telescope (fun t => s t p a) inc dec _ step
  rw [first,last,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range] at all
  simpa only [inc,dec,Fin.is_lt,↓reduceDIte,m] using all

/-- Use disjoint dummy copies of the labels missing at the source point.
Adding the same dummies at the target point preserves every column total. -/
theorem padded_moves {r k : ℕ} (x y : Layout k (Fin r))
    (xx : ∀ p a, x p a ≤ 1) (yy : ∀ p a, y p a ≤ 1)
    (rows : ∀ p, ∑ a, x p a=∑ a, y p a) (cols : ∀ a, ∑ p, x p a=∑ p, y p a) :
    Moves k (Fin r ⊕ Fin r) (fun p => Sum.elim (x p) (fun a => 1-x p a))
      (fun p => Sum.elim (y p) (fun a => 1-x p a)) := by
  have sumX (p : Point k) : (∑ a, x p a)+(∑ a, (1-x p a))=r := by
    rw [← sum_add_distrib]
    have one (a : Fin r) : x p a+(1-x p a)=1 := by have := xx p a; omega
    simp [one]
  apply integral_moves k r
  · constructor
    · rintro p (a | a)
      · exact xx p a
      · exact Nat.sub_le _ _
    · intro p
      simpa [Fintype.sum_sum_type] using sumX p
  · constructor
    · rintro p (a | a)
      · exact yy p a
      · exact Nat.sub_le _ _
    · intro p
      simpa [Fintype.sum_sum_type,← rows p] using sumX p
  · rintro (a | a)
    · exact cols a
    · rfl

private theorem count_fibers {E Y : Type*} [Fintype Y] [DecidableEq Y] (s : Finset E) (f : E → Y) :
    ∑ y : Y, (s.filter (fun e => f e=y)).card=s.card := by
  classical
  simp only [card_filter]
  rw [sum_comm]
  simp

open scoped Classical in
noncomputable def requestCount (s : Finset D) (point : D → X) (color : D → A) (p : X) (a : A) :=
  (s.filter (fun e => point e=p ∧ color e=a)).card

open scoped Classical in
private theorem request_row [Fintype A] (s : Finset D) (point : D → X) (color : D → A) (p : X) :
    ∑ a, requestCount s point color p a = (s.filter (fun e => point e=p)).card := by
  classical
  have h := count_fibers (s.filter (fun e => point e=p)) color
  simpa only [requestCount,filter_filter] using h

open scoped Classical in
private theorem request_col [Fintype X] (s : Finset D) (point : D → X) (color : D → A) (a : A) :
    ∑ p, requestCount s point color p a = (s.filter (fun e => color e=a)).card := by
  classical
  have h := count_fibers (s.filter (fun e => color e=a)) point
  simpa only [requestCount,filter_filter,and_comm] using h

open scoped Classical in
private theorem push_balance [Fintype L] (Q : Finset D) (tail head : D → L) (bal : Balanced tail head Q)
    (g : L → X) (p : X) : (Q.filter (fun e => g (head e)=p)).card=(Q.filter (fun e => g (tail e)=p)).card := by
  classical
  have eq (m : D → L) : (Q.filter (fun e => g (m e)=p)).card =
      ∑ v ∈ univ.filter (fun v => g v=p), (Q.filter (fun e => m e=v)).card := by
    symm
    rw [sum_filter]
    have ext (v : L) : (if g v=p then (Q.filter (fun e => m e=v)).card else 0) =
        ((Q.filter (fun e => g (m e)=p)).filter (fun e => m e=v)).card := by
      by_cases hv : g v=p
      · simp only [hv,ite_true]
        apply congrArg Finset.card
        ext e
        simp only [mem_filter]
        aesop
      · simp only [hv,ite_false,eq_comm (a := 0),card_eq_zero]
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨hp,hv'⟩ := mem_filter.mp he
        exact hv (hv' ▸ (mem_filter.mp hp).2)
    simp_rw [ext]
    exact count_fibers _ m
  rw [eq head,eq tail]
  exact sum_congr rfl (fun v _ => (bal v).symm)

open scoped Classical in
/-- Properly assign request labels before the remainder is chosen. For every
balanced remainder, produce its cube moves with the prescribed label flows
and equal traffic in the two directions of each scheduled cube edge. -/
theorem route_requests [Fintype D] [Fintype L] (tail head : D → L) (k r : ℕ) (g : L → Point k)
    (left : ∀ p, Fintype.card {e // g (head e)=p} ≤ r)
    (right : ∀ p, Fintype.card {e // g (tail e)=p} ≤ r) :
    ∃ color : D → Fin r,
      (∀ e f, color e=color f → (g (head e)=g (head f) ∨ g (tail e)=g (tail f)) → e=f) ∧
      ∀ Q : Finset D, Balanced tail head Q →
        let x := requestCount Q (fun e => g (head e)) color
        let y := requestCount Q (fun e => g (tail e)) color
        Moves k (Fin r ⊕ Fin r) (fun p => Sum.elim (x p) (fun a => 1-x p a))
          (fun p => Sum.elim (y p) (fun a => 1-x p a)) := by
  classical
  obtain ⟨color,proper⟩ := Requests.bipartite_request_coloring (fun e => g (head e)) (fun e => g (tail e)) r rfl left right
  refine ⟨color,proper,?_⟩
  intro Q bal
  have one (m : D → L) (inj : ∀ e f, color e=color f → g (m e)=g (m f) → e=f) (p a) :
      requestCount Q (fun e => g (m e)) color p a ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    simp only [mem_filter] at he hf
    have l := he.2
    have u := hf.2
    exact inj e f (l.2.trans u.2.symm) (l.1.trans u.1.symm)
  apply padded_moves
  · exact one head (fun e f same points => proper e f same (Or.inl points))
  · exact one tail (fun e f same points => proper e f same (Or.inr points))
  · intro p
    rw [request_row,request_row]
    exact push_balance Q tail head bal g p
  · intro a
    rw [request_col,request_col]

section Private

variable {Forw Back : L → Type*}
variable (height : L → ℕ) (oldOwner : D → T)
  (positive : (l : L) → Forw l → T) (negative : (l : L) → Back l → T)
  (fc : (l : L) → Forw l ↪ Point (height l+1)) (bc : (l : L) → Back l ↪ Point (height l+1))

/-- Each old edge and each signed private copy has one fixed triangle owner.
The independent embeddings permit different padding widths on different links. -/
def privateTriangle (a : T) : Set (D ⊕ Copies height)
  | .inl e => oldOwner e=a
  | .inr ⟨l,s⟩ =>
    (∃ z, positive l z=a ∧ s=front (height l) (fc l z)) ∨
    (∃ z, negative l z=a ∧ s=back (height l) (bc l z))

open scoped Classical in
theorem select_private [∀ l, Fintype (Forw l)] [∀ l, Fintype (Back l)] (Q : Set D)
    (use : T → Prop) (old : ∀ e, use (oldOwner e) ↔ e ∈ Q)
    (balance : ∀ l, (univ.filter (fun z => use (positive l z))).card =
      (univ.filter (fun z => use (negative l z))).card) :
    ∃ chosen, ExactCover (family height (privateTriangle height oldOwner positive negative fc bc)) chosen
      (Sum.elim Q (fun _ => True)) := by
  classical
  let tri := privateTriangle height oldOwner positive negative fc bc
  have dis (a b : T) (ne : a ≠ b) : Disjoint (tri a) (tri b) := by
    apply Set.disjoint_left.mpr
    rintro (e | ⟨l,s⟩) ha hb
    · exact ne ((show oldOwner e=a from ha).symm.trans hb)
    · rcases ha with ⟨u,ua,eu⟩ | ⟨u,ua,eu⟩ <;> rcases hb with ⟨v,vb,ev⟩ | ⟨v,vb,ev⟩
      · have eq := (fc l).injective (congrArg Prod.snd (Sum.inl.inj (eu.symm.trans ev)))
        exact ne (ua.symm.trans ((congrArg (positive l) eq).trans vb))
      · have eq := eu.symm.trans ev; cases eq
      · have eq := eu.symm.trans ev; cases eq
      · have eq := (bc l).injective (congrArg Prod.snd (Sum.inr.inj (eu.symm.trans ev)))
        exact ne (ua.symm.trans ((congrArg (negative l) eq).trans vb))
  have eligible (a : T) (l : L) (s) (hit : Sum.inr ⟨l,s⟩ ∈ tri a) : Boundary (height l) s := by
    rcases hit with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> rfl
  have original (e : D) : touched tri use (.inl e) ↔ e ∈ Q := by
    constructor
    · rintro ⟨a,ha,hit⟩
      exact (old e).mp ((show oldOwner e=a from hit) ▸ ha)
    · exact fun h => ⟨oldOwner e,(old e).mpr h,rfl⟩
  apply finish_links _ tri dis eligible Q use original
  intro l
  have forward : univ.filter (fun p => touched tri use (.inr ⟨l,front (height l) p⟩)) =
      (univ.filter (fun z => use (positive l z))).image (fc l) := by
    ext p
    constructor
    · intro hit
      obtain ⟨a,ha,raw⟩ := (mem_filter.mp hit).2
      rcases raw with ⟨z,uz,eq⟩ | ⟨z,_,eq⟩
      · exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,uz ▸ ha⟩,(congrArg Prod.snd (Sum.inl.inj eq)).symm⟩
      · cases eq
    · intro hit
      obtain ⟨z,uz,rfl⟩ := mem_image.mp hit
      exact mem_filter.mpr ⟨mem_univ _,positive l z,(mem_filter.mp uz).2,Or.inl ⟨z,rfl,rfl⟩⟩
  have backward : univ.filter (fun p => touched tri use (.inr ⟨l,back (height l) p⟩)) =
      (univ.filter (fun z => use (negative l z))).image (bc l) := by
    ext p
    constructor
    · intro hit
      obtain ⟨a,ha,raw⟩ := (mem_filter.mp hit).2
      rcases raw with ⟨z,_,eq⟩ | ⟨z,uz,eq⟩
      · cases eq
      · exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,uz ▸ ha⟩,(congrArg Prod.snd (Sum.inr.inj eq)).symm⟩
    · intro hit
      obtain ⟨z,uz,rfl⟩ := mem_image.mp hit
      exact mem_filter.mpr ⟨mem_univ _,negative l z,(mem_filter.mp uz).2,Or.inr ⟨z,rfl,rfl⟩⟩
  rw [forward,backward,card_image_of_injective _ (fc l).injective,
    card_image_of_injective _ (bc l).injective,balance l]

end Private

section Distributed

variable {V E : Type}

abbrev Label (r : ℕ) := Fin r ⊕ Fin r
abbrev Time (k : ℕ) := Fin (schedule k).length

def flip (k : ℕ) (t : Time k) : Point k → Point k := (schedule k)[t.val]

private noncomputable def rank (k : ℕ) (p : Point k) : ℕ := (Fintype.equivFin (Point k) p).val

/-- A horizontal auxiliary link is indexed once at each prescribed time. Its
representative is the lower-ranked end of that coordinate pair. -/
abbrev Horizontal (k : ℕ) := {tp : Time k × Point k // rank k tp.2 < rank k (flip k tp.1 tp.2)}

abbrev Link (V : Type*) (k r : ℕ) :=
  (V × Label r) ⊕ V ⊕ (Point k × Label r) ⊕ Horizontal k

abbrev Triangle (E : Type*) (k r : ℕ) := (E × Fin 3) ⊕ (Time k × Point k × Label r)

variable (k r : ℕ) (tail head : E → V) (g : V → Point k) (color : E → Fin r)

/-- Raw directed arc occurrences on a link. Every summand identifies the
request or the movement which owns that particular copy of the arc. -/
def Token : Link V k r → Bool → Type _
  | .inl (v,a), _ =>
    {e : E // head e=v ∧ Sum.inl (color e)=a} ⊕ {e : E // tail e=v ∧ Sum.inl (color e)=a}
  | .inr (.inl v), false => {e : E // head e=v}
  | .inr (.inl v), true => {e : E // tail e=v}
  | .inr (.inr (.inl (p,a))), false => {e : E // g (head e)=p ∧ Sum.inl (color e)=a} ⊕ Time k
  | .inr (.inr (.inl (p,a))), true => {e : E // g (tail e)=p ∧ Sum.inl (color e)=a} ⊕ Time k
  | .inr (.inr (.inr _)), _ => Label r

noncomputable instance [Fintype E] (l : Link V k r) (b : Bool) : Fintype (Token k r tail head g color l b) := by
  classical
  rcases l with (⟨v,a⟩ | v | ⟨p,a⟩ | u) <;> cases b <;> unfold Token <;> infer_instance

/-- The three request triangles and the movement triangles own all their
arc copies individually. Opposite copies have distinct slot names. -/
def owner : (l : Link V k r) → (b : Bool) → Token k r tail head g color l b → Triangle E k r
  | .inl (_,_), false, .inl e => .inl (e.val,0)
  | .inl (_,_), false, .inr e => .inl (e.val,2)
  | .inl (_,_), true, .inl e => .inl (e.val,1)
  | .inl (_,_), true, .inr e => .inl (e.val,0)
  | .inr (.inl _), false, e => .inl (e.val,1)
  | .inr (.inl _), true, e => .inl (e.val,2)
  | .inr (.inr (.inl (_,_))), false, .inl e => .inl (e.val,1)
  | .inr (.inr (.inl (_,_))), true, .inl e => .inl (e.val,2)
  | .inr (.inr (.inl (p,a))), false, .inr t => .inr (t,flip k t p,a)
  | .inr (.inr (.inl (p,a))), true, .inr t => .inr (t,p,a)
  | .inr (.inr (.inr h)), false, a => .inr (h.val.1,h.val.2,a)
  | .inr (.inr (.inr h)), true, a => .inr (h.val.1,flip k h.val.1 h.val.2,a)

private def selected (Q : Finset E) (M : Time k → Point k → Label r → ℕ) : Triangle E k r → Prop
  | .inl (e,_) => e ∈ Q
  | .inr (t,p,a) => M t p a=1

private noncomputable def sats {U : Type*} (P : U → Prop) := Nat.card {x // P x}

private theorem eq_sats {U : Type*} [Fintype U] (P : U → Prop) [DecidablePred P] :
    (univ.filter P).card=sats P := by
  rw [sats,Nat.card_eq_fintype_card,Fintype.card_subtype]

private theorem sats_congr {U : Type*} {P Q : U → Prop} (h : ∀ u, P u ↔ Q u) : sats P=sats Q :=
  congrArg sats (funext (fun u => propext (h u)))

open scoped Classical in
private theorem subtype_count [Fintype E] (Q : Finset E) (P : E → Prop) :
    (univ.filter (fun z : {e // P e} => z.val ∈ Q)).card=(Q.filter P).card := by
  classical
  rw [← card_image_of_injective _ Subtype.val_injective]
  congr 1
  ext e
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp hz).2,z.property⟩
  · intro h
    obtain ⟨hq,hp⟩ := mem_filter.mp h
    exact mem_image.mpr ⟨⟨e,hp⟩,mem_filter.mpr ⟨mem_univ _,hq⟩,rfl⟩

open scoped Classical in
private theorem subtype_sats [Fintype E] (Q : Finset E) (P : E → Prop) :
    sats (fun z : {e // P e} => z.val ∈ Q)=(Q.filter P).card := by
  simpa only [eq_sats] using subtype_count Q P

open scoped Classical in
private theorem sum_count {U W : Type*} [Fintype U] [Fintype W] (P : U ⊕ W → Prop) :
    (univ.filter P).card=(univ.filter (fun u => P (.inl u))).card+
      (univ.filter (fun w => P (.inr w))).card := by
  classical
  rw [card_filter,Fintype.sum_sum_type,card_filter,card_filter]

private theorem sats_sum {U W : Type*} [Fintype U] [Fintype W] (P : U ⊕ W → Prop) :
    sats P=sats (fun u => P (.inl u))+sats (fun w => P (.inr w)) := by
  classical
  simpa only [eq_sats] using sum_count P

open scoped Classical in
private theorem binary_count {U : Type*} [Fintype U] (w : U → ℕ) (binary : ∀ u, w u ≤ 1) :
    (univ.filter (fun u => w u=1)).card=∑ u, w u := by
  rw [card_filter]
  apply sum_congr rfl
  intro u _
  have h := binary u
  split <;> omega

open scoped Classical in
private theorem source_count [Fintype E] (Q : Finset E) (m : E → Point k) (a : Label r) (p : Point k) :
    sats (fun z : {e : E // m e=p ∧ Sum.inl (color e)=a} => z.val ∈ Q) =
      Sum.elim (requestCount Q m color p) (fun _ => 0) a := by
  apply (subtype_sats Q (fun e => m e=p ∧ Sum.inl (color e)=a)).trans
  cases a with
  | inl i =>
    unfold requestCount
    apply congrArg Finset.card
    ext e
    simp
  | inr i => simp

open scoped Classical in
/-- Every link balances for the chosen movements and the selected request
triangles. This computes the actual numbers of private tokens on both sides
of all four kinds of link. -/
theorem selected_balance [Fintype E] [Fintype V] (Q : Finset E) (bal : Balanced tail head Q)
    (moves : Moves k (Label r)
      (fun p => Sum.elim (requestCount Q (fun e => g (head e)) color p)
        (fun a => 1-requestCount Q (fun e => g (head e)) color p a))
      (fun p => Sum.elim (requestCount Q (fun e => g (tail e)) color p)
        (fun a => 1-requestCount Q (fun e => g (head e)) color p a))) :
    ∃ use : Triangle E k r → Prop, (∀ e i, use (.inl (e,i)) ↔ e ∈ Q) ∧
      ∀ l : Link V k r, (univ.filter (fun z => use (owner k r tail head g color l false z))).card =
        (univ.filter (fun z => use (owner k r tail head g color l true z))).card := by
  classical
  obtain ⟨M,binary,traffic,flow⟩ := moves.exists_moves
  refine ⟨selected k r Q M,fun _ _ => Iff.rfl,?_⟩
  intro l
  simp only [eq_sats]
  rcases l with (⟨v,a⟩ | v | ⟨p,a⟩ | q)
  · apply sats_congr
    rintro (z | z) <;> rfl
  · change sats (fun z : {e : E // head e=v} => z.val ∈ Q)=sats (fun z : {e : E // tail e=v} => z.val ∈ Q)
    have hh := subtype_count Q (fun e => head e=v)
    have ht := subtype_count Q (fun e => tail e=v)
    rw [eq_sats] at hh ht
    exact hh.trans ((bal v).symm.trans ht.symm)
  · let input := requestCount Q (fun e => g (head e)) color p
    let output := requestCount Q (fun e => g (tail e)) color p
    let left : ({e : E // g (head e)=p ∧ Sum.inl (color e)=a} ⊕ Time k) → Prop :=
      Sum.elim (fun z => z.val ∈ Q) (fun t => M t (flip k t p) a=1)
    let right : ({e : E // g (tail e)=p ∧ Sum.inl (color e)=a} ⊕ Time k) → Prop :=
      Sum.elim (fun z => z.val ∈ Q) (fun t => M t p a=1)
    have leftEq (z : _) : selected k r Q M (owner k r tail head g color (.inr (.inr (.inl (p,a)))) false z) ↔ left z := by
      cases z <;> rfl
    have rightEq (z : _) : selected k r Q M (owner k r tail head g color (.inr (.inr (.inl (p,a)))) true z) ↔ right z := by
      cases z <;> rfl
    apply (sats_congr leftEq).trans
    apply Eq.trans _ (sats_congr rightEq).symm
    apply (sats_sum left).trans
    apply Eq.trans _ (sats_sum right).symm
    change sats (fun z : {e : E // g (head e)=p ∧ Sum.inl (color e)=a} => z.val ∈ Q)+
        sats (fun t => M t (flip k t p) a=1) =
      sats (fun z : {e : E // g (tail e)=p ∧ Sum.inl (color e)=a} => z.val ∈ Q)+sats (fun t => M t p a=1)
    have inc := binary_count _ (fun t => binary t (flip k t p) a)
    have dec := binary_count _ (fun t => binary t p a)
    rw [eq_sats] at inc dec
    rw [source_count,source_count,inc,dec]
    cases a with
    | inl i => exact flow p (.inl i)
    | inr i =>
      have h := flow p (.inr i)
      change (1-input i)+(∑ t, M t (flip k t p) (.inr i)) =
        (1-input i)+(∑ t, M t p (.inr i)) at h
      simpa only [Sum.elim_inr,zero_add] using Nat.add_left_cancel h
  · change sats (fun a => M q.val.1 q.val.2 a=1) = sats (fun a => M q.val.1 (flip k q.val.1 q.val.2) a=1)
    have left := binary_count _ (binary q.val.1 q.val.2)
    have right := binary_count _ (binary q.val.1 (flip k q.val.1 q.val.2))
    rw [eq_sats] at left right
    exact left.trans ((traffic _ _).trans right.symm)

/-- No copies are added on an empty link. This is essential for the degree
estimate when there are many possible old-vertex/label pairs. -/
abbrev Present := {l : Link V k r // Nonempty (Token k r tail head g color l false) ∨ Nonempty (Token k r tail head g color l true)}

variable [Fintype E]

noncomputable def capacity (l : Present k r tail head g color) : ℕ :=
  max (Fintype.card (Token k r tail head g color l.val false)) (Fintype.card (Token k r tail head g color l.val true))

noncomputable def height (l : Present k r tail head g color) := (capacity k r tail head g color l).log2

private theorem positive_capacity (l : Present k r tail head g color) : 0 < capacity k r tail head g color l := by
  rcases l.property with h | h
  · exact (Fintype.card_pos_iff.mpr h).trans_le (Nat.le_max_left _ _)
  · exact (Fintype.card_pos_iff.mpr h).trans_le (Nat.le_max_right _ _)

noncomputable def address (l : Present k r tail head g color) (b : Bool) :
    Token k r tail head g color l.val b ↪ Point (height k r tail head g color l+1) := by
  classical
  let n := capacity k r tail head g color l
  have small : Fintype.card (Token k r tail head g color l.val b) ≤ n := by
    cases b
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _
  have hn : n≠0 := (positive_capacity k r tail head g color l).ne'
  have bound : Fintype.card (Token k r tail head g color l.val b) ≤ Fintype.card (Point (height k r tail head g color l+1)) := by
    rw [point_card]
    exact small.trans ((Nat.log2_lt hn).mp (Nat.lt_succ_self n.log2)).le
  exact (Fintype.equivFin _).toEmbedding.trans ((Fin.castLEEmb bound).trans (Fintype.equivFin _).symm.toEmbedding)

theorem link_cost (l : Present k r tail head g color) :
    Fintype.card (Slot (lastStage (height k r tail head g color l)) (Point (height k r tail head g color l+1))) ≤
      8*(1+(capacity k r tail head g color l).log2)*capacity k r tail head g color l := by
  let n := capacity k r tail head g color l
  have hn := positive_capacity k r tail head g color l
  have small : 2^n.log2 ≤ n := Nat.log2_self_le hn.ne'
  rw [slot_card]
  change 4*(n.log2+1)*2^(n.log2+1) ≤ 8*(1+n.log2)*n
  rw [pow_succ]
  calc
    4*(n.log2+1)*(2^n.log2*2) = 8*(1+n.log2)*(2^n.log2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ small

noncomputable def distributedTriangle := privateTriangle (height k r tail head g color)
  (fun e : E => (Sum.inl (e,0) : Triangle E k r))
  (fun l => owner k r tail head g color l.val false)
  (fun l => owner k r tail head g color l.val true)
  (fun l => address k r tail head g color l false)
  (fun l => address k r tail head g color l true)

open scoped Classical in
/-- The distributed fixed family. Every balanced query is covered using its
chosen old arcs and every auxiliary copy, with no further choices in the family
or in the tags of the request triangles. -/
theorem distributed_cover [Fintype V] (left : ∀ p, Fintype.card {e // g (head e)=p} ≤ r)
    (right : ∀ p, Fintype.card {e // g (tail e)=p} ≤ r) :
    ∃ color : E → Fin r,
      (∀ e f, color e=color f → (g (head e)=g (head f) ∨ g (tail e)=g (tail f)) → e=f) ∧
      ∀ Q : Finset E, Balanced tail head Q →
        ∃ use, ExactCover (family (height k r tail head g color) (distributedTriangle k r tail head g color))
          use (Sum.elim (Q : Set E) (fun _ => True)) := by
  classical
  obtain ⟨c,proper,routing⟩ := route_requests tail head k r g left right
  refine ⟨c,proper,?_⟩
  intro Q bal
  obtain ⟨u,old,count⟩ := selected_balance k r tail head g c Q bal (routing Q bal)
  exact select_private (height k r tail head g c) (fun e : E => (Sum.inl (e,0) : Triangle E k r))
    (fun l => owner k r tail head g c l.val false) (fun l => owner k r tail head g c l.val true)
    (fun l => address k r tail head g c l false) (fun l => address k r tail head g c l true)
    (Q : Set E) u (fun e => old e 0) (fun l => count l.val)

end Distributed

end Overfull.FormalCirculation
