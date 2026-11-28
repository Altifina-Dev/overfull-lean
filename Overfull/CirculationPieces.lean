import Overfull.PhysicalPieces
import Overfull.CirculationTheorem

/-! Physical realizations of the fixed, distributed triangles and digons in
the circulation extension. Fresh colours may coincide with old colours. -/

namespace Overfull.CirculationPieces
open Overfull.Cube Overfull.FormalCirculation Overfull.FormalCirculation.Endpoints
open Finset SimpleGraph PhysicalPieces SwitchAssembly
open scoped Classical

variable {E U : Type} {V C : Type*} [Fintype E] [Fintype U] {k r : ℕ}
variable (G : SimpleGraph V) (P : V → Finset C)
variable (tail head : E → U) (g : U → Point k) (c : E → Fin r)
variable (oldMark : U → Mark V C) (newColor : Point k ⊕ Label r → C)

abbrev Copy := Copies (height k r tail head g c)
abbrev Part := Triangle E k r ⊕ Digons (height k r tail head g c)

def mark : Vertex U k r → Mark V C := Sum.elim oldMark (fun n => .c (newColor n))

omit [Fintype U] in
private theorem color_new (x : Vertex U k r) (h : ¬isOld x) : (mark oldMark newColor x).phase=.c := by
  cases x with
  | inl u => exact (h trivial).elim
  | inr n => rfl

private theorem chooseRow (x y : Mark V C) (h : x.phase=.c ∨ y.phase=.c) :
    ∃ a : Aux V C, a.start=x ∧ a.finish=y := by
  cases x with
  | a v =>
    cases y with
    | a u | b u => simp [Mark.phase] at h
    | c d => exact ⟨.ac v d,rfl,rfl⟩
  | b v =>
    cases y with
    | a u | b u => simp [Mark.phase] at h
    | c d => exact ⟨.bc v d,rfl,rfl⟩
  | c d =>
    cases y with
    | a u => exact ⟨.ca d u,rfl,rfl⟩
    | b u => exact ⟨.cb d u,rfl,rfl⟩
    | c t => exact ⟨.cc d t,rfl,rfl⟩

variable {W M : ℝ} (ext : Extension tail head g c W M)
include ext in
private theorem chosen (a : Copy tail head g c) : ∃ z : Aux V C,
    z.start=mark oldMark newColor (edgeEnds tail head g c (.inr a)).1 ∧
    z.finish=mark oldMark newColor (edgeEnds tail head g c (.inr a)).2 := by
  apply chooseRow
  exact (ext.auxiliary a).imp (color_new oldMark newColor _) (color_new oldMark newColor _)

/-- The five native replacement types assigned to the private copies. -/
noncomputable def row (a : Copy tail head g c) : Aux V C :=
  (chosen tail head g c oldMark newColor ext a).choose

variable (valid : ∀ e, Step G P (oldMark (tail e)) (oldMark (head e)))

def oldStep (e : E) : Old G P := ⟨_,_,valid e⟩

noncomputable def listed (j : Part tail head g c) : Finset (Copy tail head g c) :=
  univ.filter (fun a => Sum.inr a ∈ family (height k r tail head g c) (distributedTriangle k r tail head g c) j)

def parts (j : Part tail head g c) : Set (Copy tail head g c ⊕ E) :=
  {a | Sum.swap a∈family (height k r tail head g c) (distributedTriangle k r tail head g c) j}

private theorem source (a : Edge tail head g c) :
    leftEnd G P (row tail head g c oldMark newColor ext) (oldStep G P tail head oldMark valid) (Sum.swap a) =
      mark oldMark newColor (edgeEnds tail head g c a).1 := by
  cases a with
  | inl e => rfl
  | inr a => exact (chosen tail head g c oldMark newColor ext a).choose_spec.1

private theorem target (a : Edge tail head g c) :
    rightEnd G P (row tail head g c oldMark newColor ext) (oldStep G P tail head oldMark valid) (Sum.swap a) =
      mark oldMark newColor (edgeEnds tail head g c a).2 := by
  cases a with
  | inl e => rfl
  | inr a => exact (chosen tail head g c oldMark newColor ext a).choose_spec.2

include ext in
private theorem ports {S : Type} (j : Part tail head g c) (slot : S ↪ Edge tail head g c)
    (reach : ∀ e, e∈family (height k r tail head g c) (distributedTriangle k r tail head g c) j ↔ ∃ i, slot i=e) :
    let port := slot.trans (Equiv.sumComm _ _).toEmbedding
    Set.range port=parts tail head g c j ∧
    (∀ i e, port i=.inl e → e∈(univ : Finset (Copy tail head g c)) ∧ e∈listed tail head g c j) ∧
    (∀ i u t v, port i=.inr t → port u=.inr v → i=u) := by
  let port := slot.trans (Equiv.sumComm _ _).toEmbedding
  have eq (i) : port i=Sum.swap (slot i) := rfl
  have ht (e) : e∈parts tail head g c j ↔ ∃ i, port i=e := by
    rw [parts,Set.mem_ofPred_eq,reach]
    constructor
    · rintro ⟨i,h⟩
      exact ⟨i,by rw [eq,h,Sum.swap_swap]⟩
    · rintro ⟨i,h⟩
      exact ⟨i,by rw [←h,eq,Sum.swap_swap]⟩
  refine ⟨Set.ext (fun e => (ht e).symm),?_,?_⟩
  · intro i e h
    exact ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,(ht _).mpr ⟨i,h⟩⟩⟩
  · intro i u t v a b
    have aa : j=.inl (.inl (t,0)) := (ext.original t j).mp ((ht _).mpr ⟨i,a⟩)
    have bb : j=.inl (.inl (v,0)) := (ext.original v j).mp ((ht _).mpr ⟨u,b⟩)
    have same : t=v := congrArg Prod.fst (Sum.inl.inj (Sum.inl.inj (aa.symm.trans bb)))
    exact port.injective (a.trans ((congrArg Sum.inr same).trans b.symm))

variable [DecidableEq V] [DecidableEq C] (A B : Finset V) (D : Finset C)
  {F : Finset (Sym2 (V ⊕ C))} {q : ℕ} {xs : Copy tail head g c → List (V ⊕ C)}

include valid in
private theorem realized_ring {S : Type} [Fintype S] (j : Part tail head g c) (slot : S ↪ Edge tail head g c)
    (reach : ∀ e, e∈family (height k r tail head g c) (distributedTriangle k r tail head g c) j ↔ ∃ i, slot i=e)
    (cycle : Equiv.Perm S) (nontrivial : ∀ i, cycle i≠i) (short : Fintype.card S ≤ 3)
    (glue : ∀ i, (edgeEnds tail head g c (slot i)).2=(edgeEnds tail head g c (slot (cycle i))).1)
    (layout : HostTrails.Layout (host G P) (A.image Sum.inl) (B.image Sum.inl) (D.image Sum.inr)
      (fun i => (row tail head g c oldMark newColor ext i).kind) (listed tail head g c) F q univ xs) :
    ∃ f : Circuit G P, f.size≤5 ∧ f.physicalEdges G =
      {x | ∃ a ∈ parts tail head g c j, x ∈ replacement (fun i => (row tail head g c oldMark newColor ext i).kind)
        xs (fun e => s((oldMark (tail e)).physical,(oldMark (head e)).physical)) a} ∧
      ((∀ u, belongs A B D (mark oldMark newColor u)) → ∀ i, f.originals (i,false)∈A ∧ f.originals (i,true)∈B) := by
  obtain ⟨range,uses,one⟩ := ports tail head g c ext j slot reach
  let port := slot.trans (Equiv.sumComm _ _).toEmbedding
  have joins (i : S) : rightEnd G P (row tail head g c oldMark newColor ext) (oldStep G P tail head oldMark valid) (port i) =
      leftEnd G P (row tail head g c oldMark newColor ext) (oldStep G P tail head oldMark valid) (port (cycle i)) := by
    exact (target G P tail head g c oldMark newColor ext valid _).trans
      ((congrArg (mark oldMark newColor) (glue i)).trans (source G P tail head g c oldMark newColor ext valid _).symm)
  obtain ⟨f,n,foot,sided⟩ := circuit_of_layout_sided G P A B D _ (oldStep G P tail head oldMark valid)
    layout j port cycle uses one nontrivial joins short
  refine ⟨f,n,?_,fun all => sided (fun i => ?_)⟩
  case refine_2 =>
    change belongs A B D (leftEnd G P (row tail head g c oldMark newColor ext)
      (oldStep G P tail head oldMark valid) (Sum.swap (slot i)))
    rw [source]
    exact all _
  change Set.range (port : S → _) = parts tail head g c j at range
  rw [range] at foot
  exact foot

include valid in
/-- Every digon and every triangle of the single fixed extension has its own
matching and its exact physical footprint, simultaneously in one host layout. -/
theorem circuits_sided (layout : HostTrails.Layout (host G P) (A.image Sum.inl) (B.image Sum.inl) (D.image Sum.inr)
      (fun i => (row tail head g c oldMark newColor ext i).kind) (listed tail head g c) F q univ xs) :
    ∃ f : Part tail head g c → Circuit G P, (∀ j, (f j).size≤5) ∧
      (∀ j, (f j).physicalEdges G =
      {x | ∃ a ∈ parts tail head g c j, x ∈ replacement (fun i => (row tail head g c oldMark newColor ext i).kind)
        xs (fun e => s((oldMark (tail e)).physical,(oldMark (head e)).physical)) a}) ∧
      ((∀ u, belongs A B D (mark oldMark newColor u)) → ∀ j i,
        (f j).originals (i,false)∈A ∧ (f j).originals (i,true)∈B) := by
  suffices h : ∀ j, ∃ f : Circuit G P, f.size≤5 ∧ f.physicalEdges G =
      {x | ∃ a ∈ parts tail head g c j, x ∈ replacement (fun i => (row tail head g c oldMark newColor ext i).kind)
        xs (fun e => s((oldMark (tail e)).physical,(oldMark (head e)).physical)) a} ∧
      ((∀ u, belongs A B D (mark oldMark newColor u)) → ∀ i, f.originals (i,false)∈A ∧ f.originals (i,true)∈B) by
    choose f size footprint sided using h
    exact ⟨f,size,footprint,fun allowed j => sided j allowed⟩
  rintro (t|d)
  · obtain ⟨_,_,_,slot,injective,reach,ends⟩ := ext.triangles t
    let cycle := Equiv.addRight (1 : Fin 3)
    refine realized_ring G P tail head g c oldMark newColor ext valid A B D (.inl t) ⟨slot,injective⟩ reach
      cycle (fun i => by fin_cases i <;> decide) (by decide) ?_ layout
    intro i
    change (edgeEnds tail head g c (slot i)).2=(edgeEnds tail head g c (slot (cycle i))).1
    rw [ends,ends]
    fin_cases i <;> rfl
  · obtain ⟨x,y,ne,reach,flip,_⟩ := ext.digons d
    let slot : Bool → Edge tail head g c := fun b => if b then y else x
    have inj : Function.Injective slot := by
      intro a b eq
      cases a <;> cases b
      · rfl
      · exact (ne eq).elim
      · exact (ne eq.symm).elim
      · rfl
    have hits (a) : a∈family (height k r tail head g c) (distributedTriangle k r tail head g c) (.inr d) ↔
        ∃ i, slot i=a := by
      rw [reach]
      constructor
      · rintro (rfl|rfl)
        · exact ⟨false,rfl⟩
        · exact ⟨true,rfl⟩
      · rintro ⟨i,rfl⟩
        cases i <;> simp [slot]
    let cycle : Equiv.Perm Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
    have ends (i : Bool) : (edgeEnds tail head g c (slot i)).2=(edgeEnds tail head g c (slot (cycle i))).1 := by
      cases i
      · exact congrArg Prod.snd flip
      · exact (congrArg Prod.fst flip).symm
    exact realized_ring G P tail head g c oldMark newColor ext valid A B D (.inr d) ⟨slot,inj⟩ hits
      cycle (by decide) (by decide) ends layout

include valid in
theorem circuits (layout : HostTrails.Layout (host G P) (A.image Sum.inl) (B.image Sum.inl) (D.image Sum.inr)
      (fun i => (row tail head g c oldMark newColor ext i).kind) (listed tail head g c) F q univ xs) :
    ∃ f : Part tail head g c → Circuit G P, (∀ j, (f j).size≤5) ∧
      ∀ j, (f j).physicalEdges G =
      {x | ∃ a ∈ parts tail head g c j, x ∈ replacement (fun i => (row tail head g c oldMark newColor ext i).kind)
        xs (fun e => s((oldMark (tail e)).physical,(oldMark (head e)).physical)) a} := by
  obtain ⟨f,sz,foot,_⟩ := circuits_sided G P tail head g c oldMark newColor ext valid A B D layout
  exact ⟨f,sz,foot⟩

private def code (u : Mark V C) : (V ⊕ C) × Bool :=
  match u with
  | .a x => (.inl x,false)
  | .b x => (.inl x,true)
  | .c x => (.inr x,false)

omit [DecidableEq V] [DecidableEq C] in
private theorem code_injective : Function.Injective (code (V:=V) (C:=C)) := by
  rintro (x|x|x) (y|y|y) h <;> simp_all [code]

private def key : Vertex U k r → (V ⊕ C) × Bool :=
  Sum.elim (fun u => code (oldMark u)) (fun n => (.inr (newColor n),true))

omit [DecidableEq V] [DecidableEq C] in
private theorem code_old (u : Mark V C) (c : C) : code u ≠ (Sum.inr c,true) := by
  cases u <;> simp [code]

omit [Fintype U] [DecidableEq V] [DecidableEq C] in
private theorem key_injective (oldInj : Function.Injective oldMark) (newInj : Function.Injective newColor) :
    Function.Injective (key oldMark newColor) := by
  rintro (u|u) (v|v) h
  · exact congrArg Sum.inl (oldInj (code_injective h))
  · exact (code_old (oldMark u) (newColor v) h).elim
  · exact (code_old (oldMark v) (newColor u) h.symm).elim
  · exact congrArg Sum.inr (newInj (Sum.inr.inj (congrArg Prod.fst h)))

omit [Fintype U] [DecidableEq V] [DecidableEq C] in
private theorem key_fst (p : Vertex U k r) : (key oldMark newColor p).1=(mark oldMark newColor p).physical := by
  cases p with
  | inr => rfl
  | inl u => change (code (oldMark u)).1=(oldMark u).physical; cases oldMark u <;> rfl

/-- At most two formal vertices are identified at an actual host vertex.
An ordinary original has at most one A and one B copy, and a color has at
most one old and one new copy. -/
theorem physical_fibers (oldInj : Function.Injective oldMark) (newInj : Function.Injective newColor)
    (z : V ⊕ C) : (univ.filter (fun p => (mark oldMark newColor p).physical=z)).card≤2 := by
  have inj : Set.InjOn (fun p => (key oldMark newColor p).2)
      ↑(univ.filter (fun p => (mark oldMark newColor p).physical=z)) := by
    intro u hu v hv eq
    exact key_injective oldMark newColor oldInj newInj
      (Prod.ext ((key_fst oldMark newColor u).trans
        (((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm).trans (key_fst oldMark newColor v).symm)) eq)
  exact (card_le_card_of_injOn _ (fun _ _ => mem_univ _) inj).trans (show (univ : Finset Bool).card≤2 by decide)

include ext in
theorem listed_small (j : Part tail head g c) : (listed tail head g c j).card≤3 := by
  have sub (t : Finset (Edge tail head g c)) (cover : ∀ p∈listed tail head g c j, Sum.inr p∈t) :
      (listed tail head g c j).card≤t.card :=
    card_le_card_of_injOn Sum.inr cover (fun _ _ _ _ => Sum.inr.inj)
  cases j with
  | inl t =>
    obtain ⟨_,_,_,slot,_,reach,_⟩ := ext.triangles t
    apply (sub (univ.image slot) ?_).trans (card_image_le.trans (by simp))
    intro p hp
    obtain ⟨i,h⟩ := (reach _).mp (mem_filter.mp hp).2
    exact mem_image.mpr ⟨i,mem_univ _,h⟩
  | inr d =>
    obtain ⟨x,y,_,reach,_,_⟩ := ext.digons d
    apply (sub {x,y} ?_).trans (card_le_two.trans (by decide))
    intro p hp
    simpa only [mem_insert,mem_singleton] using (reach _).mp (mem_filter.mp hp).2

include ext in
theorem listed_frequency (a : Copy tail head g c) :
    (univ.filter (fun j => a∈listed tail head g c j)).card≤4 := by
  simpa [listed] using ext.frequency (.inr a)

include ext in
private theorem copy_degree (u : Vertex U k r) (d : ℕ) (cap : M ≤ d) :
    (univ.filter (fun a : Copy tail head g c =>
      (edgeEnds tail head g c (.inr a)).1=u ∨ (edgeEnds tail head g c (.inr a)).2=u)).card≤d := by
  let pred (e : Edge tail head g c) := (edgeEnds tail head g c e).1=u ∨ (edgeEnds tail head g c e).2=u
  have n : (univ.filter pred).card=Load.count pred := by
    rw [Load.count,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have bound : (univ.filter pred).card ≤ d := by
    have hh := (ext.degree u).trans cap
    rw [n]
    exact_mod_cast hh
  apply LE.le.trans _ bound
  exact card_le_card_of_injOn Sum.inr (fun e he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩)
    (fun _ _ _ _ => Sum.inr.inj)

/-- The true auxiliary trails inherit a uniform endpoint load after the two
ordinary shores and all formal color labels are identified in the host. -/
theorem physical_degree (oldInj : Function.Injective oldMark) (newInj : Function.Injective newColor)
    (d : ℕ) (cap : M≤d) (z : V ⊕ C) :
    (univ.filter (fun a => z∈HostTrails.ends (row tail head g c oldMark newColor ext a).kind)).card ≤ 2*d := by
  let pre := univ.filter (fun p => (mark oldMark newColor p).physical=z)
  let incidents (p : Vertex U k r) := univ.filter (fun a : Copy tail head g c =>
    (edgeEnds tail head g c (.inr a)).1=p ∨ (edgeEnds tail head g c (.inr a)).2=p)
  have subset : univ.filter (fun a => z∈HostTrails.ends (row tail head g c oldMark newColor ext a).kind)
      ⊆ pre.biUnion incidents := by
    intro a ha
    let w := row tail head g c oldMark newColor ext a
    have s : w.kind.src=w.start.physical := by cases w <;> rfl
    have t : w.kind.dst=w.finish.physical := by cases w <;> rfl
    have ends := (chosen tail head g c oldMark newColor ext a).choose_spec
    have h : z=w.start.physical ∨ z=w.finish.physical := by
      have hit : z∈HostTrails.ends w.kind := (mem_filter.mp ha).2
      simpa only [HostTrails.ends,mem_insert,mem_singleton,s,t] using hit
    rcases h with h|h
    · refine mem_biUnion.mpr ⟨(edgeEnds tail head g c (.inr a)).1,mem_filter.mpr ⟨mem_univ _,?_⟩,
        mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩⟩
      exact (congrArg Mark.physical ends.1).symm.trans h.symm
    · refine mem_biUnion.mpr ⟨(edgeEnds tail head g c (.inr a)).2,mem_filter.mpr ⟨mem_univ _,?_⟩,
        mem_filter.mpr ⟨mem_univ _,Or.inr rfl⟩⟩
      exact (congrArg Mark.physical ends.2).symm.trans h.symm
  exact (card_le_card subset).trans ((card_biUnion_le_card_mul pre incidents d
    (fun p _ => copy_degree tail head g c ext p d cap)).trans
    (Nat.mul_le_mul_right _ (physical_fibers oldMark newColor oldInj newInj z)))

include ext in
theorem total_copies (d : ℕ) (cap : M≤d) :
    Fintype.card (Copy tail head g c)≤Fintype.card (Vertex U k r)*d := by
  let incidents (p : Vertex U k r) := univ.filter (fun a : Copy tail head g c =>
    (edgeEnds tail head g c (.inr a)).1=p ∨ (edgeEnds tail head g c (.inr a)).2=p)
  have sub : (univ : Finset (Copy tail head g c)) ⊆ univ.biUnion incidents := by
    intro a _
    exact mem_biUnion.mpr ⟨_,mem_univ _,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩⟩
  simpa only [card_univ] using (card_le_card sub).trans (card_biUnion_le_card_mul univ incidents d
    (fun p _ => copy_degree tail head g c ext p d cap))

def available (s : Mark V C) : Prop := match s with
  | .a v => v∈A
  | .b v => v∈B
  | .c x => x∈D

omit [Fintype U] [DecidableEq V] [DecidableEq C] in
private theorem allowedEnd (oldAvailable : ∀ u, available A B D (oldMark u))
    (newAvailable : ∀ n, newColor n∈D) (u : Vertex U k r) : available A B D (mark oldMark newColor u) := by
  cases u with
  | inl u => exact oldAvailable u
  | inr n => exact newAvailable n

private theorem valid_row (z : Aux V C) (s : available A B D z.start) (t : available A B D z.finish) :
    z.kind.valid (A.image Sum.inl) (B.image Sum.inl) (D.image Sum.inr) := by
  cases z <;> exact ⟨mem_image_of_mem _ s,mem_image_of_mem _ t⟩

variable [Fintype V] [Fintype C]

include valid in
/-- Choose the simultaneous layout and realize every physical piece from the
extension, the native density, and the numeric slack in the greedy trail lemma.
The physical degree after all replacements is bounded in the same conclusion. -/
theorem realize_sided (oldInj : Function.Injective oldMark) (newInj : Function.Injective newColor)
    (oldAvailable : ∀ u, available A B D (oldMark u)) (newAvailable : ∀ n, newColor n∈D)
    {gain missing d oldDegree : ℕ}
    (den : HostTrails.Density (host G P) (A.image Sum.inl) (B.image Sum.inl) (D.image Sum.inr) gain missing)
    (initial : ∀ z, (HostTrails.forbiddenNeighbors F z).card≤oldDegree)
    (cap : M≤d) (hq : 0<q)
    (space : 4*(Fintype.card (Vertex U k r)*d)/q+72+6+2*(oldDegree+6*(2*d+q))<gain) :
    ∃ xs : Copy tail head g c → List (V ⊕ C), ∃ f : Part tail head g c → Circuit G P,
      HostTrails.Layout (host G P) (A.image Sum.inl) (B.image Sum.inl) (D.image Sum.inr)
        (fun i => (row tail head g c oldMark newColor ext i).kind) (listed tail head g c) F q univ xs ∧
      (∀ z, (HostTrails.forbiddenNeighbors (F ∪ HostTrails.usedEdges (fun i =>
        (row tail head g c oldMark newColor ext i).kind) xs univ) z).card≤oldDegree+6*(2*d+q)) ∧
      (∀ j, (f j).size≤5) ∧ (∀ j, (f j).physicalEdges G =
      {x | ∃ a ∈ parts tail head g c j, x ∈ replacement (fun i => (row tail head g c oldMark newColor ext i).kind)
        xs (fun e => s((oldMark (tail e)).physical,(oldMark (head e)).physical)) a}) ∧
      (∀ j i, (f j).originals (i,false)∈A ∧ (f j).originals (i,true)∈B) := by
  let rr := row tail head g c oldMark newColor ext
  have fits (a : Copy tail head g c) :
      (rr a).kind.valid (A.image Sum.inl) (B.image Sum.inl) (D.image Sum.inr) := by
    obtain ⟨s,t⟩ := (chosen tail head g c oldMark newColor ext a).choose_spec
    apply valid_row A B D
    · rw [show (rr a).start = _ from s]
      exact allowedEnd oldMark newColor A B D oldAvailable newAvailable _
    · rw [show (rr a).finish = _ from t]
      exact allowedEnd oldMark newColor A B D oldAvailable newAvailable _
  have smaller := Nat.div_le_div_right (Nat.mul_le_mul_left 4 (total_copies tail head g c ext d cap)) (c:=q)
  obtain ⟨ys,layout,deg⟩ := HostTrails.simultaneous (host G P) den univ (fun a => (rr a).kind)
    (listed tail head g c) F (fun a _ => fits a) (listed_small tail head g c ext)
    (listed_frequency tail head g c ext) initial (physical_degree tail head g c oldMark newColor ext oldInj newInj d cap)
    hq (by rw [card_univ]; omega)
  obtain ⟨f,small,foot,sided⟩ := circuits_sided G P tail head g c oldMark newColor ext valid A B D layout
  exact ⟨ys,f,layout,deg,small,foot,sided (fun u => by
    have h := allowedEnd oldMark newColor A B D oldAvailable newAvailable u
    cases hm : mark oldMark newColor u <;> rw [hm] at h <;> exact h)⟩

include valid in
theorem realize (oldInj : Function.Injective oldMark) (newInj : Function.Injective newColor)
    (oldAvailable : ∀ u, available A B D (oldMark u)) (newAvailable : ∀ n, newColor n∈D)
    {gain missing d oldDegree : ℕ}
    (den : HostTrails.Density (host G P) (A.image Sum.inl) (B.image Sum.inl) (D.image Sum.inr) gain missing)
    (initial : ∀ z, (HostTrails.forbiddenNeighbors F z).card≤oldDegree)
    (cap : M≤d) (hq : 0<q)
    (space : 4*(Fintype.card (Vertex U k r)*d)/q+72+6+2*(oldDegree+6*(2*d+q))<gain) :
    ∃ xs : Copy tail head g c → List (V ⊕ C), ∃ f : Part tail head g c → Circuit G P,
      HostTrails.Layout (host G P) (A.image Sum.inl) (B.image Sum.inl) (D.image Sum.inr)
        (fun i => (row tail head g c oldMark newColor ext i).kind) (listed tail head g c) F q univ xs ∧
      (∀ z, (HostTrails.forbiddenNeighbors (F ∪ HostTrails.usedEdges (fun i =>
        (row tail head g c oldMark newColor ext i).kind) xs univ) z).card≤oldDegree+6*(2*d+q)) ∧
      (∀ j, (f j).size≤5) ∧ ∀ j, (f j).physicalEdges G =
      {x | ∃ a ∈ parts tail head g c j, x ∈ replacement (fun i => (row tail head g c oldMark newColor ext i).kind)
        xs (fun e => s((oldMark (tail e)).physical,(oldMark (head e)).physical)) a} := by
  obtain ⟨ys,f,layout,deg,sz,foot,_⟩ := realize_sided G P tail head g c oldMark newColor ext valid
    A B D oldInj newInj oldAvailable newAvailable den initial cap hq space
  exact ⟨ys,f,layout,deg,sz,foot⟩

end Overfull.CirculationPieces
