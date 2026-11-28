import Overfull.SwitchAssembly

/-! Read each physical circuit from the successive original and color roles in
a closed family of directed paths. Old shores may coincide in the host. -/

namespace Overfull.PhysicalPieces

open SimpleGraph Finset
open SwitchAssembly

variable {V C K : Type*} (G : SimpleGraph V) (P : V → Finset C)

inductive Mark (V C : Type*) where
  | a (v : V)
  | b (v : V)
  | c (v : C)
  deriving DecidableEq

inductive Phase where | a | b | c
  deriving DecidableEq

def Phase.next : Phase → Phase
  | .a => .b
  | .b => .c
  | .c => .a

private theorem Phase.inj : Function.Injective Phase.next := by
  intro x y eq
  cases x <;> cases y <;> simp_all [Phase.next]

def Mark.phase : Mark V C → Phase
  | .a _ => .a
  | .b _ => .b
  | .c _ => .c

def Mark.physical : Mark V C → V ⊕ C
  | .a x | .b x => .inl x
  | .c y => .inr y

def Step : Mark V C → Mark V C → Prop
  | .a x,.b y => G.Adj x y
  | .b y,.c c => c ∈ P y
  | .c c,.a x => c ∈ P x
  | _,_ => False

private theorem phase_step {x y : Mark V C} (h : Step G P x y) : y.phase=x.phase.next := by
  cases x <;> cases y <;> simp_all [Mark.phase,Phase.next,Step]

private def Fiber (node : K → Mark V C) (p : Phase) := {x : K // (node x).phase=p}

private noncomputable instance [Fintype K] (node : K → Mark V C) (p : Phase) : Fintype (Fiber node p) := by
  classical
  unfold Fiber
  infer_instance

private def advance (node : K → Mark V C) (next : Equiv.Perm K)
    (ok : ∀ i, (node (next i)).phase=(node i).phase.next) (p : Phase) :
    Fiber node p ≃ Fiber node p.next where
  toFun x := ⟨next x.val,(ok _).trans (congrArg Phase.next x.property)⟩
  invFun y := ⟨next.symm y.val,Phase.inj ((ok _).symm.trans (by simpa only [Equiv.apply_symm_apply] using y.property))⟩
  left_inv x := Subtype.ext (next.symm_apply_apply x.val)
  right_inv y := Subtype.ext (next.apply_symm_apply y.val)

private def aval {x : Mark V C} (p : x.phase=.a) : V := match x,p with | .a a,_ => a
private def bval {x : Mark V C} (p : x.phase=.b) : V := match x,p with | .b b,_ => b
private def cval {x : Mark V C} (p : x.phase=.c) : C := match x,p with | .c c,_ => c

private theorem eq_a {x : Mark V C} (p : x.phase=.a) : x=.a (aval p) := by cases x <;> first | rfl | contradiction
private theorem eq_b {x : Mark V C} (p : x.phase=.b) : x=.b (bval p) := by cases x <;> first | rfl | contradiction
private theorem eq_c {x : Mark V C} (p : x.phase=.c) : x=.c (cval p) := by cases x <;> first | rfl | contradiction

/-- Cyclic triples indexed in a finite type are reindexed in the exact format
required by the local path absorbers. -/
private theorem label_circuit {I : Type*} [Fintype I] (a b : I → V) (c : I → C) (next : Equiv.Perm I)
    (inj : Function.Injective (fun z : I × Bool => if z.2 then b z.1 else a z.1))
    (ab : ∀ i, G.Adj (a i) (b i)) (ca : ∀ i, c i ∈ P (a i)) (bc : ∀ i, c (next i) ∈ P (b i)) :
    ∃ f : Circuit G P, f.size=Fintype.card I ∧ f.physicalEdges G =
      {e | ∃ i, e=s(Sum.inr (c i),Sum.inl (a i)) ∨ e=s(Sum.inl (a i),Sum.inl (b i)) ∨
        e=s(Sum.inl (b i),Sum.inr (c (next i)))} ∧
      ∀ i, ∃ j, f.originals (i,false)=a j ∧ f.originals (i,true)=b j := by
  classical
  let p := (Fintype.equivFin I).symm
  let old : Fin (Fintype.card I) × Bool ↪ V :=
    ((Equiv.prodCongr p (Equiv.refl Bool)).toEmbedding).trans ⟨_,inj⟩
  let n := (p.trans next).trans p.symm
  have step (i) : p (n i)=next (p i) := p.apply_symm_apply _
  let f : Circuit G P := ⟨_,old,fun i => c (p i),n,fun i => ab (p i),fun i => ca (p i),
    fun i => by change c (p (n i)) ∈ P (b (p i)); rw [step]; exact bc _⟩
  refine ⟨f,rfl,?_,fun i => ⟨p i,rfl,rfl⟩⟩
  ext e
  constructor
  · rintro ⟨i,h | h | h⟩
    · exact ⟨p i,Or.inl h⟩
    · exact ⟨p i,Or.inr (Or.inl h)⟩
    · refine ⟨p i,Or.inr (Or.inr ?_)⟩
      change e=s(Sum.inl (b (p i)),Sum.inr (c (p (n i)))) at h
      rwa [step] at h
  · rintro ⟨i,hi⟩
    obtain ⟨j,rfl⟩ := p.surjective i
    refine ⟨j,?_⟩
    rcases hi with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · apply Or.inr (Or.inr _)
      change e=s(Sum.inl (b (p j)),Sum.inr (c (p (n j))))
      rwa [step]

/-- A cyclic successor on physical occurrences constructs the circuit and its
matching. Distinct color occurrences may have the same physical color. -/
theorem circuit_of_successor [Fintype K] (node : K → Mark V C) (next : Equiv.Perm K)
    (steps : ∀ i, Step G P (node i) (node (next i)))
    (uniqueOriginals : ∀ i j v, (node i).physical=Sum.inl v → (node j).physical=Sum.inl v → i=j) :
    ∃ f : Circuit G P, 3*f.size=Fintype.card K ∧
      f.physicalEdges G = {e | ∃ i, e=s((node i).physical,(node (next i)).physical)} ∧
      ∀ i, .a (f.originals (i,false))∈Set.range node ∧ .b (f.originals (i,true))∈Set.range node := by
  classical
  have ok := fun i => phase_step G P (steps i)
  let ab : Fiber node .a ≃ Fiber node .b := advance node next ok .a
  let bc : Fiber node .b ≃ Fiber node .c := advance node next ok .b
  let ca : Fiber node .c ≃ Fiber node .a := advance node next ok .c
  let succ := (ab.trans bc).trans ca
  let a (i : Fiber node .a) := aval i.property
  let b (i : Fiber node .a) := bval (ab i).property
  let c (i : Fiber node .a) := cval (ca.symm i).property
  have A (i : Fiber node .a) : node i.val=.a (a i) := eq_a i.property
  have B (i : Fiber node .a) : node (next i.val)=.b (b i) := eq_b (ab i).property
  have C (i : Fiber node .a) : node (next.symm i.val)=.c (c i) := eq_c (ca.symm i).property
  have pred (i : Fiber node .a) : ca.symm (succ i)=bc (ab i) := ca.symm_apply_apply _
  have D (i : Fiber node .a) : node (next (next i.val))=.c (c (succ i)) :=
    (congrArg (fun z : Fiber node .c => node z.val) (pred i).symm).trans (eq_c (ca.symm (succ i)).property)
  have eligibleA (i : Fiber node .a) : c i ∈ P (a i) := by
    have h := steps (next.symm i.val)
    rw [next.apply_symm_apply,C,A] at h
    exact h
  have eligibleB (i : Fiber node .a) : c (succ i) ∈ P (b i) := by
    have h := steps (next i.val)
    rw [B,D] at h
    exact h
  have adjacent (i : Fiber node .a) : G.Adj (a i) (b i) := by
    have h := steps i.val
    rw [A,B] at h
    exact h
  have equality (i j : Fiber node .a) : a i=a j → i=j := by
    intro h
    apply Subtype.ext
    exact uniqueOriginals i.val j.val (a i) (by rw [A]; rfl) (by rw [A,←h]; rfl)
  have eqB (i j : Fiber node .a) : b i=b j → i=j := by
    intro h
    apply Subtype.ext
    apply next.injective
    exact uniqueOriginals _ _ (b i) (by rw [B]; rfl) (by rw [B,←h]; rfl)
  have neAB (i j : Fiber node .a) : a i ≠ b j := by
    intro h
    have eq := uniqueOriginals i.val (next j.val) (a i) (by rw [A]; rfl) (by rw [B,←h]; rfl)
    have bad := (A i).symm.trans ((congrArg node eq).trans (B j))
    cases bad
  have inj : Function.Injective (fun z : Fiber node .a × Bool => if z.2 then b z.1 else a z.1) := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    cases u <;> cases v <;> simp at h ⊢
    · exact equality _ _ h
    · exact (neAB _ _ h).elim
    · exact (neAB _ _ h.symm).elim
    · exact eqB _ _ h
  obtain ⟨f,size,footprint,origin⟩ := label_circuit G P a b c succ inj adjacent eligibleA eligibleB
  have cardAll : Fintype.card K=Fintype.card (Fiber node .a)+Fintype.card (Fiber node .b)+Fintype.card (Fiber node .c) := by
    let split : K ≃ (Fiber node .a ⊕ Fiber node .b ⊕ Fiber node .c) := {
      toFun := fun i => match h : (node i).phase with
        | .a => .inl ⟨i,h⟩
        | .b => .inr (.inl ⟨i,h⟩)
        | .c => .inr (.inr ⟨i,h⟩)
      invFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
      left_inv := by intro i; dsimp; split <;> rfl
      right_inv := by
        rintro (⟨i,h⟩ | ⟨i,h⟩ | ⟨i,h⟩) <;> dsimp [Sum.elim] <;> split <;>
          first | rfl | (rename_i hh; cases h.symm.trans hh) }
    simpa [Fintype.card_sum,Nat.add_assoc] using Fintype.card_congr split
  have countB := Fintype.card_congr ab
  have countC := Fintype.card_congr bc
  have side (i : Fin f.size) : .a (f.originals (i,false))∈Set.range node ∧
      .b (f.originals (i,true))∈Set.range node := by
    obtain ⟨j,u,v⟩ := origin i
    exact And.intro (show .a (f.originals (i,false))∈Set.range node from ⟨j.val,by rw [u,A]⟩)
      (show .b (f.originals (i,true))∈Set.range node from ⟨next j.val,by rw [v,B]⟩)
  refine ⟨f,by omega,?_,side⟩
  rw [footprint]
  ext e
  constructor
  · rintro ⟨i,h | h | h⟩
    · refine ⟨next.symm i.val,?_⟩
      rw [next.apply_symm_apply,C,A]
      exact h
    · refine ⟨i.val,?_⟩
      rw [A,B]
      exact h
    · refine ⟨next i.val,?_⟩
      rw [B,D]
      exact h
  · rintro ⟨j,rfl⟩
    cases hj : (node j).phase with
    | a =>
      let i : Fiber node .a := ⟨j,hj⟩
      refine ⟨i,Or.inr (Or.inl ?_)⟩
      change s((node i.val).physical,(node (next i.val)).physical)=_
      rw [A,B]
      rfl
    | b =>
      obtain ⟨i,eq⟩ := ab.surjective ⟨j,hj⟩
      have eq' : next i.val=j := congrArg Subtype.val eq
      refine ⟨i,Or.inr (Or.inr ?_)⟩
      rw [←eq',B,D]
      rfl
    | c =>
      let u : Fiber node .c := ⟨j,hj⟩
      let i := ca u
      have eq : next.symm i.val=j := congrArg Subtype.val (ca.symm_apply_apply u)
      refine ⟨i,Or.inl ?_⟩
      rw [←eq,next.apply_symm_apply,C,A]
      rfl

/-- One physical row, with both labelled endpoints included. -/
structure Word where
  start : Mark V C
  middle : List (Mark V C)
  finish : Mark V C
  valid : HostTrails.Steps (Step G P) start middle finish

private abbrev Slots {S : Type*} (m : S → ℕ) := (i : S) × Fin (m i+1)
private abbrev Inside {S : Type*} (m : S → ℕ) := (i : S) × Fin (m i)

private def firstView {S : Type*} (m : S → ℕ) : Slots m ≃ S ⊕ Inside m where
  toFun := fun ⟨i,j⟩ => Fin.cases (.inl i) (fun h => .inr ⟨i,h⟩) j
  invFun := Sum.elim (fun i => ⟨i,0⟩) (fun ⟨i,j⟩ => ⟨i,j.succ⟩)
  left_inv := by rintro ⟨i,j⟩; induction j using Fin.cases <;> rfl
  right_inv := by rintro (i | ⟨i,j⟩) <;> rfl

private def lastView {S : Type*} (m : S → ℕ) : Slots m ≃ S ⊕ Inside m where
  toFun := fun ⟨i,j⟩ => Fin.lastCases (.inl i) (fun h => .inr ⟨i,h⟩) j
  invFun := Sum.elim (fun i => ⟨i,Fin.last _⟩) (fun ⟨i,j⟩ => ⟨i,j.castSucc⟩)
  left_inv := by rintro ⟨i,j⟩; induction j using Fin.lastCases <;> simp
  right_inv := by rintro (i | ⟨i,j⟩) <;> simp

private def joinedNext {S : Type*} (m : S → ℕ) (cycle : Equiv.Perm S) : Equiv.Perm (Slots m) :=
  (lastView m).trans ((Equiv.sumCongr cycle (Equiv.refl _)).trans (firstView m).symm)

private theorem joined_last {S : Type*} (m : S → ℕ) (cycle : Equiv.Perm S) (i : S) :
    joinedNext m cycle ⟨i,Fin.last _⟩ = ⟨cycle i,0⟩ := by
  simp [joinedNext,lastView,firstView]

private theorem joined_mid {S : Type*} (m : S → ℕ) (cycle : Equiv.Perm S) (i : S) (j : Fin (m i)) :
    joinedNext m cycle ⟨i,j.castSucc⟩=⟨i,j.succ⟩ := by
  simp [joinedNext,lastView,firstView]

private def after {X : Type*} : (xs : List X) → X → Fin (xs.length+1) → X
  | [],b,_ => b
  | x::xs,b,i => Fin.cases x (after xs b) i

private theorem after_last {X : Type*} (xs : List X) (b : X) :
    after xs b (Fin.last _) = b := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

private theorem after_mid {X : Type*} (xs : List X) (b : X) (j : Fin xs.length) :
    after xs b j.castSucc=xs.get j := by
  induction xs with
  | nil => exact Fin.elim0 j
  | cons x xs ih => induction j using Fin.cases with
    | zero => rfl
    | succ j => exact ih j

private theorem step_at {X : Type*} (R : X → X → Prop) (a b : X) (xs : List X)
    (h : HostTrails.Steps R a xs b) (j : Fin (xs.length+1)) :
    R ((a::xs).get j) (after xs b j) := by
  induction xs generalizing a with
  | nil => simpa [after,HostTrails.Steps] using h
  | cons x xs ih => induction j using Fin.cases with
    | zero => exact h.1
    | succ j => exact ih x h.2 j

private theorem edges_at {X U : Type*} (p : X → U) (a b : X) (xs : List X) (e : Sym2 U) :
    e ∈ HostTrails.edges (p a) (xs.map p) (p b) ↔
    ∃ j : Fin (xs.length+1), e=s(p ((a::xs).get j),p (after xs b j)) := by
  induction xs generalizing a with
  | nil => simp [HostTrails.edges,after]
  | cons x xs ih =>
    change e ∈ (s(p a,p x)::HostTrails.edges (p x) (xs.map p) (p b)) ↔ _
    rw [List.mem_cons,ih]
    constructor
    · rintro (h | ⟨j,h⟩)
      · exact ⟨0,h⟩
      · exact ⟨j.succ,h⟩
    · rintro ⟨j,h⟩
      cases j using Fin.cases with
      | zero => exact Or.inl h
      | succ j => exact Or.inr ⟨j,h⟩

private theorem inside_get_inj {X U : Type*} (p : X → U) (xs : List X) (hd : (xs.map p).Nodup)
    (i j : Fin xs.length) (h : p (xs.get i)=p (xs.get j)) : i=j := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp hd
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact (fresh (List.mem_map.mpr ⟨_,List.get_mem _ j,h.symm⟩)).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (fresh (List.mem_map.mpr ⟨_,List.get_mem _ i,h⟩)).elim
      | succ j => exact congrArg Fin.succ (ih rest i j h)

/-- Gluing the rows constructs the native circuit on precisely their old and
replacement edges. Freshness is required only for original vertices. -/
theorem circuit_of_words {S : Type*} [Fintype S] (w : S → Word G P) (cycle : Equiv.Perm S)
    (glue : ∀ i, (w i).finish=(w (cycle i)).start)
    (startInj : ∀ i j v, (w i).start.physical=.inl v → (w j).start.physical=.inl v → i=j)
    (noDup : ∀ i, ((w i).middle.map Mark.physical).Nodup)
    (apart : ∀ i j, i≠j → List.Disjoint ((w i).middle.map Mark.physical) ((w j).middle.map Mark.physical))
    (avoid : ∀ i j, (w j).start.physical ∉ (w i).middle.map Mark.physical) :
    ∃ f : Circuit G P, 3*f.size=∑ i, ((w i).middle.length+1) ∧
      f.physicalEdges G={e | ∃i, e∈HostTrails.edges (w i).start.physical
        ((w i).middle.map Mark.physical) (w i).finish.physical} ∧
      ∀ i, (∃ j, Mark.a (f.originals (i,false))∈(w j).start::(w j).middle) ∧
        (∃ j, Mark.b (f.originals (i,true))∈(w j).start::(w j).middle) := by
  classical
  let m (i : S) := (w i).middle.length
  let node (t : Slots m) := ((w t.1).start::(w t.1).middle).get t.2
  let next := joinedNext m cycle
  have bridge (i : S) (j : Fin (m i+1)) : node (next ⟨i,j⟩)=after (w i).middle (w i).finish j := by
    induction j using Fin.lastCases with
    | last =>
      rw [show next ⟨i,Fin.last _⟩=⟨cycle i,0⟩ from joined_last m cycle i,after_last]
      exact (glue i).symm
    | cast j =>
      rw [show next ⟨i,j.castSucc⟩=⟨i,j.succ⟩ from joined_mid m cycle i j,after_mid]
      rfl
  have valid (t : Slots m) : Step G P (node t) (node (next t)) := by
    rcases t with ⟨i,j⟩
    rw [bridge]
    exact step_at _ _ _ _ (w i).valid j
  have mem (i : S) (j : Fin (m i)) : ((w i).middle.get j).physical ∈ (w i).middle.map Mark.physical :=
    List.mem_map.mpr ⟨_,List.get_mem _ j,rfl⟩
  have uniqueOld (t u : Slots m) (v : V) (ht : (node t).physical=.inl v)
      (hu : (node u).physical=.inl v) : t=u := by
    obtain ⟨i,t⟩ := t
    obtain ⟨j,u⟩ := u
    cases t using Fin.cases with
    | zero =>
      cases u using Fin.cases with
      | zero =>
        have eq := startInj i j v ht hu
        cases eq
        rfl
      | succ u =>
        have eq : (w i).start.physical=((w j).middle.get u).physical := ht.trans hu.symm
        exact (avoid j i (eq ▸ mem j u)).elim
    | succ t =>
      cases u using Fin.cases with
      | zero =>
        have eq : (w j).start.physical=((w i).middle.get t).physical := hu.trans ht.symm
        exact (avoid i j (eq ▸ mem i t)).elim
      | succ u =>
        have eq : ((w i).middle.get t).physical=((w j).middle.get u).physical := ht.trans hu.symm
        by_cases same : i=j
        · subst j
          rw [inside_get_inj _ _ (noDup i) t u eq]
        · exact (apart i j same (mem i t) (eq.symm ▸ mem j u)).elim
  obtain ⟨f,size,footprint,origin⟩ := circuit_of_successor G P node next valid uniqueOld
  have memWord (x : Mark V C) (h : x∈Set.range node) : ∃ j, x∈(w j).start::(w j).middle := by
    obtain ⟨⟨j,i⟩,rfl⟩ := h
    exact ⟨j,List.get_mem ((w j).start::(w j).middle) i⟩
  refine ⟨f,by simpa [Slots,m,Fintype.card_sigma] using size,?_,
    fun i => ⟨memWord _ (origin i).1,memWord _ (origin i).2⟩⟩
  rw [footprint]
  ext e
  constructor
  · rintro ⟨⟨i,j⟩,h⟩
    exact ⟨i,(edges_at Mark.physical _ _ _ _).mpr ⟨j,by rwa [bridge] at h⟩⟩
  · rintro ⟨i,h⟩
    obtain ⟨j,h⟩ := (edges_at Mark.physical _ _ _ _).mp h
    exact ⟨⟨i,j⟩,by rwa [bridge]⟩

/-- The actual undirected graph of original edges and allowed color incidences. -/
def hostAdj : V ⊕ C → V ⊕ C → Prop
  | .inl x,.inl y => G.Adj x y
  | .inr c,.inl v | .inl v,.inr c => c ∈ P v
  | .inr _,.inr _ => False

def host : SimpleGraph (V ⊕ C) where
  Adj := hostAdj G P
  symm := ⟨by rintro (u|u) (v|v) h; exact G.adj_symm h; exact h; exact h; exact h⟩
  loopless := ⟨by rintro (v|c); exact G.loopless.irrefl v; exact id⟩

private theorem host_step {x y : Mark V C} (h : (host G P).Adj x.physical y.physical)
    (roles : y.phase=x.phase.next) : Step G P x y := by
  cases x <;> cases y <;> simp_all [Mark.phase,Phase.next,host,hostAdj,Mark.physical,Step]

/-- The five auxiliary requests, with roles on identified original vertices. -/
inductive Aux (V C : Type*) where
  | cc (c d : C)
  | ac (v : V) (c : C)
  | bc (v : V) (c : C)
  | ca (c : C) (v : V)
  | cb (c : C) (v : V)

def Aux.start : Aux V C → Mark V C
  | .cc c _ | .ca c _ | .cb c _ => .c c
  | .ac v _ => .a v
  | .bc v _ => .b v

def Aux.finish : Aux V C → Mark V C
  | .cc _ c | .ac _ c | .bc _ c => .c c
  | .ca _ v => .a v
  | .cb _ v => .b v

def Aux.kind : Aux V C → HostTrails.Kind (V ⊕ C)
  | .cc a b => .cc (.inr a) (.inr b)
  | .ac a c => .ac (.inl a) (.inr c)
  | .bc b c => .bc (.inl b) (.inr c)
  | .ca c a => .ca (.inr c) (.inl a)
  | .cb c b => .cb (.inr c) (.inl b)

private theorem Aux.src_eq (r : Aux V C) : r.kind.src=r.start.physical := by cases r <;> rfl
private theorem Aux.dst_eq (r : Aux V C) : r.kind.dst=r.finish.physical := by cases r <;> rfl

private def Aux.phases : Aux V C → List Phase
  | .cc _ _ => [.a,.b]
  | .ac _ _ => [.b,.c,.a,.b]
  | .bc _ _ => [.c,.a,.b]
  | .ca _ _ => [.a,.b,.c]
  | .cb _ _ => [.a,.b,.c,.a]

private def roleSet [DecidableEq V] [DecidableEq C] (A B : Finset V) (D : Finset C) :
    Phase → Finset (V ⊕ C)
  | .a => A.image Sum.inl
  | .b => B.image Sum.inl
  | .c => D.image Sum.inr

def belongs (A B : Finset V) (D : Finset C) : Mark V C → Prop
  | .a v => v∈A
  | .b v => v∈B
  | .c c => c∈D

private theorem decorate [DecidableEq V] [DecidableEq C] (A B : Finset V) (D : Finset C)
    (xs : List (V ⊕ C)) (ps : List Phase)
    (roles : List.Forall₂ (fun x S => x∈S) xs (ps.map (roleSet A B D))) :
    ∃ ys : List (Mark V C), ys.map Mark.physical=xs ∧ ys.map Mark.phase=ps ∧ ∀ m∈ys, belongs A B D m := by
  induction ps generalizing xs with
  | nil =>
    cases roles
    exact ⟨[],rfl,rfl,fun _ h => (List.not_mem_nil h).elim⟩
  | cons p ps ih =>
    cases roles with
    | cons mem rest =>
      rename_i x xs
      obtain ⟨tail,physical,phases,tailok⟩ := ih _ rest
      have head : ∃ m : Mark V C, m.physical=x ∧ m.phase=p ∧ belongs A B D m := by
        cases p <;> obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp mem
        · exact ⟨.a v,rfl,rfl,hv⟩
        · exact ⟨.b v,rfl,rfl,hv⟩
        · exact ⟨.c v,rfl,rfl,hv⟩
      obtain ⟨m,hm,hp,ok⟩ := head
      refine ⟨m::tail,by simp [hm,physical],by simp [hp,phases],?_⟩
      intro x hit
      rcases List.mem_cons.mp hit with rfl|h
      · exact ok
      · exact tailok _ h

private theorem typed_steps (a b : Mark V C) (ys : List (Mark V C))
    (adj : HostTrails.Steps (host G P).Adj a.physical (ys.map Mark.physical) b.physical)
    (ph : HostTrails.Steps (fun p q : Phase => q=p.next) a.phase (ys.map Mark.phase) b.phase) :
    HostTrails.Steps (Step G P) a ys b := by
  induction ys generalizing a with
  | nil => exact host_step G P adj ph
  | cons x xs ih => exact ⟨host_step G P adj.1 ph.1,ih x adj.2 ph.2⟩

/-- The native placement for every row in the manuscript constructs a marked
physical word, including palette membership on every original/color edge. -/
theorem word_of_placed [DecidableEq V] [DecidableEq C] (A B : Finset V) (D : Finset C)
    (r : Aux V C) (xs : List (V ⊕ C))
    (placed : HostTrails.Placed (host G P) (A.image Sum.inl) (B.image Sum.inl) (D.image Sum.inr) r.kind xs) :
    ∃ w : Word G P, w.start=r.start ∧ w.finish=r.finish ∧ w.middle.map Mark.physical=xs ∧
      ∀ z∈w.middle, belongs A B D z := by
  have roles : r.kind.roles (A.image Sum.inl) (B.image Sum.inl) (D.image Sum.inr)=
      r.phases.map (roleSet A B D) := by cases r <;> rfl
  obtain ⟨ys,hxs,ps,ok⟩ := decorate A B D xs r.phases (roles ▸ placed.roles)
  have adj := placed.valid
  rw [Aux.src_eq,Aux.dst_eq] at adj
  have phase : HostTrails.Steps (fun p q : Phase => q=p.next) r.start.phase r.phases r.finish.phase := by
    cases r <;> simp [Aux.phases,Aux.start,Aux.finish,Mark.phase,Phase.next,HostTrails.Steps]
  exact ⟨⟨r.start,ys,r.finish,typed_steps G P _ _ _ (hxs ▸ adj) (ps ▸ phase)⟩,rfl,rfl,hxs,ok⟩

section Pieces

variable {E T J S : Type*} [DecidableEq V] [DecidableEq C] [DecidableEq E] [Fintype J] [Fintype S]

/-- An old alternative is one actual directed step of the augmented graph. -/
structure Old where
  start : Mark V C
  finish : Mark V C
  valid : Step G P start finish

def leftEnd (r : E → Aux V C) (old : T → Old G P) : E ⊕ T → Mark V C :=
  Sum.elim (fun i => (r i).start) (fun t => (old t).start)

def rightEnd (r : E → Aux V C) (old : T → Old G P) : E ⊕ T → Mark V C :=
  Sum.elim (fun i => (r i).finish) (fun t => (old t).finish)

private def interior (xs : E → List (V ⊕ C)) : E ⊕ T → List (V ⊕ C) :=
  Sum.elim xs (fun _ => [])

private theorem adjacent_slots (cycle : Equiv.Perm S) (nontrivial : ∀ i, cycle i≠i)
    (short : Fintype.card S ≤ 3) {i j : S} (ne : i≠j) : cycle i=j ∨ cycle j=i := by
  classical
  by_contra! bad
  have iN := (nontrivial i).symm
  have jN := (nontrivial j).symm
  have ijN := bad.2.symm
  have jiN := bad.1.symm
  have both : cycle i≠cycle j := fun h => ne (cycle.injective h)
  have n : ({i,j,cycle i,cycle j} : Finset S).card=4 := by
    simp [ne,iN,jN,ijN,jiN,both]
  have bound := Finset.card_le_univ ({i,j,cycle i,cycle j} : Finset S)
  omega

omit [DecidableEq V] [DecidableEq C] in
private theorem physical_step {x y : Mark V C} (h : Step G P x y) :
    (host G P).Adj x.physical y.physical := by
  cases x <;> cases y <;> simp_all [Step,host,hostAdj,Mark.physical]

/-- The physical circuit of a listed digon or triangle is obtained from the
single global placement. Prescribed original vertices are distinct because
the digon or triangle has at most three slots, auxiliary rows have a color
endpoint, and old original edges have distinct ends. -/
theorem circuit_of_layout_sided (A B : Finset V) (D : Finset C) (r : E → Aux V C)
    (old : T → Old G P) {listed : J → Finset E} {arcs : Finset E} {F : Finset (Sym2 (V ⊕ C))}
    {q : ℕ} {xs : E → List (V ⊕ C)}
    (layout : HostTrails.Layout (host G P) (A.image Sum.inl) (B.image Sum.inl) (D.image Sum.inr)
      (fun i => (r i).kind) listed F q arcs xs) (piece : J) (slot : S ↪ E ⊕ T) (cycle : Equiv.Perm S)
    (used : ∀ i e, slot i=.inl e → e∈arcs ∧ e∈listed piece)
    (singleOld : ∀ i j t u, slot i=.inr t → slot j=.inr u → i=j)
    (nontrivial : ∀ i, cycle i≠i)
    (glue : ∀ i, rightEnd G P r old (slot i)=leftEnd G P r old (slot (cycle i)))
    (short : Fintype.card S ≤ 3) :
    ∃ f : Circuit G P, f.size ≤ 5 ∧ f.physicalEdges G =
      {x | ∃ a ∈ Set.range slot, x ∈ replacement (fun i => (r i).kind) xs
        (fun t => s((old t).start.physical,(old t).finish.physical)) a} ∧
      ((∀ i, belongs A B D (leftEnd G P r old (slot i))) →
        ∀ i, f.originals (i,false)∈A ∧ f.originals (i,true)∈B) := by
  classical
  have co (e b : E) (he : e∈listed piece) (hb : b∈listed piece) : b∈HostTrails.coarcs listed e :=
    Finset.mem_biUnion.mpr ⟨piece,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,hb⟩
  have each (i : S) : ∃ w : Word G P, w.start=leftEnd G P r old (slot i) ∧
      w.finish=rightEnd G P r old (slot i) ∧ w.middle.map Mark.physical=interior xs (slot i) ∧
      ∀ z∈w.middle, belongs A B D z := by
    cases h : slot i with
    | inl e => exact word_of_placed G P A B D (r e) _ (layout.placed _ (used i e h).1)
    | inr t => exact ⟨⟨(old t).start,[],(old t).finish,(old t).valid⟩,rfl,rfl,rfl,fun _ h => (List.not_mem_nil h).elim⟩
  choose w ws wf wm internal using each
  have nodup (i : S) : ((w i).middle.map Mark.physical).Nodup := by
    rw [wm]
    cases h : slot i with
    | inl e => exact (layout.placed _ (used i e h).1).simple
    | inr _ => exact List.nodup_nil
  have apart (i j : S) (ne : i≠j) :
      List.Disjoint ((w i).middle.map Mark.physical) ((w j).middle.map Mark.physical) := by
    rw [wm,wm]
    cases hi : slot i with
    | inr _ => exact fun _ h _ => (List.not_mem_nil h).elim
    | inl e =>
      cases hj : slot j with
      | inr _ => exact fun _ _ h => (List.not_mem_nil h).elim
      | inl b =>
        have hei := used i e hi
        have hbj := used j b hj
        have eb : e≠b := by
          rintro rfl
          exact ne (slot.injective (hi.trans hj.symm))
        have d := layout.interiors e hei.1 b hbj.1 (co e b hei.2 hbj.2) eb
        exact fun _ a b => Finset.disjoint_left.mp d (List.mem_toFinset.mpr a) (List.mem_toFinset.mpr b)
  have touches (i : S) : ∃ e ∈ listed piece, (w i).start.physical∈HostTrails.ends (r e).kind := by
    cases hi : slot i with
    | inl e =>
      refine ⟨e,(used i e hi).2,?_⟩
      rw [ws,hi]
      simp [HostTrails.ends,Aux.src_eq,leftEnd]
    | inr t =>
      let j := cycle.symm i
      have ji : cycle j=i := cycle.apply_symm_apply _
      cases hj : slot j with
      | inr u =>
        have eq := singleOld j i u t hj hi
        exact (nontrivial j (ji.trans eq.symm)).elim
      | inl e =>
        refine ⟨e,(used j e hj).2,?_⟩
        have g := glue j
        rw [ji] at g
        rw [ws,←g,hj]
        simp [HostTrails.ends,Aux.dst_eq,rightEnd]
  have avoid (i j : S) : (w j).start.physical∉(w i).middle.map Mark.physical := by
    rw [wm]
    cases hi : slot i with
    | inr _ => exact List.not_mem_nil
    | inl e =>
      obtain ⟨b,hb,mem⟩ := touches j
      obtain ⟨ha,he⟩ := used i e hi
      exact fun h => Finset.disjoint_left.mp (layout.endpoints e ha b (co e b he hb)) (List.mem_toFinset.mpr h) mem
  have g (i : S) : (w i).finish=(w (cycle i)).start := (wf i).trans ((glue i).trans (ws _).symm)
  have noLoop (i : S) (v : V) (src : (leftEnd G P r old (slot i)).physical=.inl v)
      (dst : (rightEnd G P r old (slot i)).physical=.inl v) : False := by
    cases hi : slot i with
    | inl e =>
      rw [hi] at src dst
      change (r e).start.physical=.inl v at src
      change (r e).finish.physical=.inl v at dst
      cases hkind : r e <;> rw [hkind] at src dst <;> simp [Aux.start,Aux.finish,Mark.physical] at src dst
    | inr t =>
      rw [hi] at src dst
      have adj := physical_step G P (old t).valid
      change (old t).start.physical=.inl v at src
      change (old t).finish.physical=.inl v at dst
      rw [src,dst] at adj
      exact (host G P).loopless.irrefl _ adj
  have junctions (i j : S) (v : V) (hi : (w i).start.physical=.inl v)
      (hj : (w j).start.physical=.inl v) : i=j := by
    by_contra ne
    rw [ws] at hi hj
    rcases adjacent_slots cycle nontrivial short ne with eq | eq
    · exact noLoop i v hi (by rw [glue,eq]; exact hj)
    · exact noLoop j v hj (by rw [glue,eq]; exact hi)
  obtain ⟨f,size,edges,occurs⟩ := circuit_of_words G P w cycle g junctions nodup apart avoid
  have small (i : S) : (w i).middle.length+1 ≤ 5 := by
    have n := congrArg List.length (wm i)
    simp only [List.length_map] at n
    rw [n]
    cases hi : slot i with
    | inr _ => change 1 ≤ 5; decide
    | inl e =>
      have len := (layout.placed _ (used i e hi).1).roles.length_eq
      change (xs e).length+1≤5
      rw [len]
      cases r e <;> norm_num [Aux.kind,HostTrails.Kind.roles]
  have bound : ∑ i, ((w i).middle.length+1) ≤ Fintype.card S * 5 := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => small i)
  have sided (start : ∀ i, belongs A B D (leftEnd G P r old (slot i))) (i) :
      f.originals (i,false)∈A ∧ f.originals (i,true)∈B := by
    have available (x : Mark V C) (hit : ∃ j, x∈(w j).start::(w j).middle) : belongs A B D x := by
      obtain ⟨j,h⟩ := hit
      rcases List.mem_cons.mp h with rfl|h
      · rw [ws]; exact start j
      · exact internal j _ h
    exact ⟨available _ (occurs i).1,available _ (occurs i).2⟩
  refine ⟨f,by omega,?_,sided⟩
  have one (i : S) (x : Sym2 (V ⊕ C)) :
      x∈HostTrails.edges (w i).start.physical ((w i).middle.map Mark.physical) (w i).finish.physical ↔
      x∈replacement (fun i => (r i).kind) xs
        (fun t => s((old t).start.physical,(old t).finish.physical)) (slot i) := by
    rw [ws,wf,wm]
    cases slot i with
    | inl e =>
      change x∈HostTrails.edges (r e).start.physical (xs e) (r e).finish.physical ↔
        x∈HostTrails.edges (r e).kind.src (xs e) (r e).kind.dst
      rw [Aux.src_eq,Aux.dst_eq]
    | inr t => simp [leftEnd,rightEnd,interior,Sum.elim,HostTrails.edges,replacement]
  rw [edges]
  ext x
  constructor
  · rintro ⟨i,h⟩
    exact ⟨slot i,⟨i,rfl⟩,(one i x).mp h⟩
  · rintro ⟨_,⟨i,rfl⟩,h⟩
    exact ⟨i,(one i x).mpr h⟩

theorem circuit_of_layout (A B : Finset V) (D : Finset C) (r : E → Aux V C)
    (old : T → Old G P) {listed : J → Finset E} {arcs : Finset E} {F : Finset (Sym2 (V ⊕ C))}
    {q : ℕ} {xs : E → List (V ⊕ C)}
    (layout : HostTrails.Layout (host G P) (A.image Sum.inl) (B.image Sum.inl) (D.image Sum.inr)
      (fun i => (r i).kind) listed F q arcs xs) (piece : J) (slot : S ↪ E ⊕ T) (cycle : Equiv.Perm S)
    (used : ∀ i e, slot i=.inl e → e∈arcs ∧ e∈listed piece)
    (singleOld : ∀ i j t u, slot i=.inr t → slot j=.inr u → i=j)
    (nontrivial : ∀ i, cycle i≠i)
    (glue : ∀ i, rightEnd G P r old (slot i)=leftEnd G P r old (slot (cycle i)))
    (short : Fintype.card S ≤ 3) :
    ∃ f : Circuit G P, f.size ≤ 5 ∧ f.physicalEdges G =
      {x | ∃ a ∈ Set.range slot, x ∈ replacement (fun i => (r i).kind) xs
        (fun t => s((old t).start.physical,(old t).finish.physical)) a} := by
  obtain ⟨f,sz,eq,_⟩ := circuit_of_layout_sided G P A B D r old layout piece slot cycle
    used singleOld nontrivial glue short
  exact ⟨f,sz,eq⟩

end Pieces

end Overfull.PhysicalPieces
