import Overfull.PhysicalAbsorber

/-! A genuine bipartite remainder projects to a balanced circulation without
choosing directions separately for different queries. -/
namespace Overfull.BipartiteAbsorberInput
open SimpleGraph Finset PhysicalPieces SwitchAssembly
open scoped Classical

variable {V C : Type} [DecidableEq V] [DecidableEq C] (G : SimpleGraph V) (P : V → Finset C) (A : Finset V)

def mark : V ⊕ C → Mark V C
  | .inl v => if v∈A then .a v else .b v
  | .inr c => .c c

omit [DecidableEq C] in
private theorem recover (v : V ⊕ C) : (mark A v).physical=v := by
  cases v with
  | inl u => by_cases h : u∈A <;> simp [mark,h,Mark.physical]
  | inr c => rfl

omit [DecidableEq C] in
theorem mark_injective : Function.Injective (mark (C:=C) A) := by
  intro u v eq
  exact (recover A u).symm.trans ((congrArg Mark.physical eq).trans (recover A v))

variable (cross : ∀ x y, G.Adj x y → (x∈A ∧ y∉A) ∨ (y∈A ∧ x∉A))

include cross in
omit [DecidableEq V] in
private theorem orientation (e : G.edgeSet) : ∃ a∈A, ∃ b∉A, s(a,b)=e.val := by
  obtain ⟨⟨x,y⟩,h⟩ := Sym2.mk_surjective e.val
  have adj := e.property
  rw [←h] at adj
  rcases cross x y (G.mem_edgeSet.mp adj) with ⟨hx,hy⟩|⟨hy,hx⟩
  · exact ⟨x,hx,y,hy,h⟩
  · exact ⟨y,hy,x,hx,Sym2.eq_swap.trans h⟩

noncomputable def left (e : G.edgeSet) := (orientation G A cross e).choose
noncomputable def right (e : G.edgeSet) := (orientation G A cross e).choose_spec.2.choose

omit [DecidableEq V] in
private theorem left_in (e : G.edgeSet) : left G A cross e∈A := (orientation G A cross e).choose_spec.1
omit [DecidableEq V] in
private theorem right_out (e : G.edgeSet) : right G A cross e∉A := (orientation G A cross e).choose_spec.2.choose_spec.1
omit [DecidableEq V] in
private theorem pair (e : G.edgeSet) : s(left G A cross e,right G A cross e)=e.val := (orientation G A cross e).choose_spec.2.choose_spec.2

noncomputable def tail' : Resource G C → V ⊕ C
  | .inl e => .inl (left G A cross e)
  | .inr (v,c) => if v∈A then .inr c else .inl v

noncomputable def head' : Resource G C → V ⊕ C
  | .inl e => .inl (right G A cross e)
  | .inr (v,c) => if v∈A then .inl v else .inr c

omit [DecidableEq C] in
private theorem edge' (e : Resource G C) :
    s(tail' G A cross e,head' G A cross e)=physical G e := by
  rcases e with e|⟨v,c⟩
  · exact congrArg (Sym2.map Sum.inl) (pair G A cross e)
  · by_cases h : v∈A
    · simp [tail',head',h,physical,Sym2.eq_swap]
    · simp [tail',head',h,physical]

variable (O : Finset G.edgeSet) (F : Finset (V × C))

abbrev Arc := (O.disjSum F : Type)
noncomputable def tail (e : Arc G O F) : V ⊕ C := tail' G A cross e.val
noncomputable def head (e : Arc G O F) : V ⊕ C := head' G A cross e.val

omit [DecidableEq C] in
theorem project_edge (e : Arc G O F) :
    s((mark A (tail G A cross O F e)).physical,(mark A (head G A cross O F e)).physical)=physical G e.val := by
  rw [recover,recover]
  exact edge' G A cross e.val

omit [DecidableEq C] in
theorem valid (allowed : ∀ z∈F, z.2∈P z.1) (e : Arc G O F) :
    Step G P (mark A (tail G A cross O F e)) (mark A (head G A cross O F e)) := by
  rcases e with ⟨e|⟨v,c⟩,he⟩
  · have adj := G.mem_edgeSet.mp ((pair G A cross e).symm ▸ e.property)
    simpa [tail,head,tail',head',mark,left_in,right_out,Step] using adj
  · have mem := allowed (v,c) (inr_mem_disjSum.mp he)
    by_cases h : v∈A <;> simpa [tail,head,tail',head',mark,h,Step] using mem

omit [DecidableEq C] in
theorem loopless (e : Arc G O F) : tail G A cross O F e≠head G A cross O F e := by
  rcases e with ⟨e|⟨v,c⟩,he⟩
  · exact fun h => right_out G A cross e ((Sum.inl.inj h) ▸ left_in G A cross e)
  · by_cases h : v∈A <;> simp [tail,head,tail',head',h]

private theorem countSum {X Y : Type*} (s : Finset X) (t : Finset Y) (p : X ⊕ Y → Prop) [DecidablePred p] :
    ((s.disjSum t).filter p).card=(s.filter (fun x => p (.inl x))).card+(t.filter (fun y => p (.inr y))).card := by
  have eq : (s.disjSum t).filter p=(s.filter (fun x => p (.inl x))).disjSum (t.filter (fun y => p (.inr y))) := by
    ext i
    cases i <;> simp
  rw [eq,card_disjSum]

private theorem balance (Y : Finset G.edgeSet) (Z : Finset (V × C))
    (rows : ∀ v, (Y.filter (fun e => v∈e.val)).card=(Z.filter (fun z => z.1=v)).card)
    (colors : ∀ c, (Z.filter (fun z => z.1∈A ∧ z.2=c)).card=(Z.filter (fun z => z.1∉A ∧ z.2=c)).card) :
    FormalCirculation.Balanced (tail' G A cross) (head' G A cross) (Y.disjSum Z) := by
  intro v
  rw [countSum,countSum]
  have leftEdge (e : G.edgeSet) : tail' (C:=C) G A cross (.inl e)=.inl (left G A cross e) := rfl
  have rightEdge (e : G.edgeSet) : head' (C:=C) G A cross (.inl e)=.inl (right G A cross e) := rfl
  cases v with
  | inl v =>
    by_cases hv : v∈A
    · have l (e : G.edgeSet) : left G A cross e=v ↔ v∈e.val := by
        rw [←pair G A cross e,Sym2.mem_iff]
        exact ⟨fun h => Or.inl h.symm,fun h => h.elim Eq.symm (fun h => (right_out G A cross e (h ▸ hv)).elim)⟩
      have r (e : G.edgeSet) : right G A cross e≠v := fun eq => right_out G A cross e (eq.symm ▸ hv)
      have t (z : V × C) : tail' G A cross (.inr z)≠Sum.inl v := by
        rcases z with ⟨u,c⟩
        by_cases h : u∈A
        · simp [tail',h]
        · simpa [tail',h] using (show u≠v from fun eq => h (eq.symm ▸ hv))
      have h (z : V × C) : head' G A cross (.inr z)=Sum.inl v ↔ z.1=v := by
        rcases z with ⟨u,c⟩
        by_cases h : u∈A
        · simp [head',h]
        · simp [head',h,show u≠v from fun eq => h (eq.symm ▸ hv)]
      simpa only [t,h,leftEdge,rightEdge,Sum.inl.injEq,l,r,filter_false,card_empty,Nat.add_zero,Nat.zero_add] using rows v
    · have l (e : G.edgeSet) : left G A cross e≠v := fun eq => hv (eq ▸ left_in G A cross e)
      have r (e : G.edgeSet) : right G A cross e=v ↔ v∈e.val := by
        rw [←pair G A cross e,Sym2.mem_iff]
        exact ⟨fun h => Or.inr h.symm,fun h => h.elim (fun h => (hv (h.symm ▸ left_in G A cross e)).elim) Eq.symm⟩
      have t (z : V × C) : tail' G A cross (.inr z)=Sum.inl v ↔ z.1=v := by
        rcases z with ⟨u,c⟩
        by_cases h : u∈A
        · simp [tail',h,show u≠v from fun eq => hv (eq ▸ h)]
        · simp [tail',h]
      have h (z : V × C) : head' G A cross (.inr z)≠Sum.inl v := by
        rcases z with ⟨u,c⟩
        by_cases h : u∈A
        · simpa [head',h] using (show u≠v from fun eq => hv (eq ▸ h))
        · simp [head',h]
      simpa only [t,h,leftEdge,rightEdge,Sum.inl.injEq,l,r,filter_false,card_empty,Nat.add_zero,Nat.zero_add] using (rows v).symm
  | inr c =>
    have t (z : V × C) : tail' G A cross (.inr z)=Sum.inr c ↔ z.1∈A ∧ z.2=c := by
      rcases z with ⟨v,d⟩
      by_cases h : v∈A <;> simp [tail',h]
    have h (z : V × C) : head' G A cross (.inr z)=Sum.inr c ↔ z.1∉A ∧ z.2=c := by
      rcases z with ⟨v,d⟩
      by_cases hv : v∈A <;> simp [head',hv]
    simpa only [t,h,leftEdge,rightEdge,Sum.inl_ne_inr,filter_false,card_empty,Nat.zero_add] using colors c

private theorem align {T : Type*} (s : Finset T) (p : T → Prop) (d e : DecidablePred p) :
    (@Finset.filter T p d s).card=(@Finset.filter T p e s).card := by rw [Subsingleton.elim d e]

/-- The selected old arcs are precisely the selected physical edges. -/
theorem query (Y : Finset G.edgeSet) (Z : Finset (V × C)) (ys : Y⊆O) (zs : Z⊆F)
    (rows : ∀ v, (Y.filter (fun e => v∈e.val)).card=(Z.filter (fun z => z.1=v)).card)
    (colors : ∀ c, (Z.filter (fun z => z.1∈A ∧ z.2=c)).card=(Z.filter (fun z => z.1∉A ∧ z.2=c)).card) :
    PhysicalAbsorber.projects G (tail G A cross O F) (head G A cross O F) (mark A)
      ((Y.disjSum Z : Finset _) : Set _) := by
  let I := Y.disjSum Z
  have sub : I⊆O.disjSum F := by
    rintro (x|z) h
    · exact inl_mem_disjSum.mpr (ys (inl_mem_disjSum.mp h))
    · exact inr_mem_disjSum.mpr (zs (inr_mem_disjSum.mp h))
  let S := (O.disjSum F).attach.filter (fun e => e.val∈I)
  have rep (e : Arc G O F) : e∈S ↔ e.val∈I := by simp [S]
  have count (f : Resource G C → V ⊕ C) (x : V ⊕ C) :
      (S.filter (fun e => f e.val=x)).card=(I.filter (fun e => f e=x)).card := by
    have image : (S.filter (fun e => f e.val=x)).image Subtype.val=I.filter (fun e => f e=x) := by
      ext a
      constructor
      · intro h
        obtain ⟨e,he,rfl⟩ := mem_image.mp h
        exact mem_filter.mpr ⟨(rep e).mp (mem_filter.mp he).1,(mem_filter.mp he).2⟩
      · intro h
        obtain ⟨inI,eq⟩ := mem_filter.mp h
        exact mem_image.mpr ⟨⟨a,sub inI⟩,mem_filter.mpr ⟨(rep _).mpr inI,eq⟩,rfl⟩
    rw [←image,card_image_of_injective _ Subtype.val_injective]
  have bal := balance G A cross Y Z rows colors
  let phys (e : Arc G O F) := s((mark A (tail G A cross O F e)).physical,(mark A (head G A cross O F e)).physical)
  have pr (e : Arc G O F) : phys e=physical G e.val := by
    rw [show phys e=s((mark A (tail G A cross O F e)).physical,(mark A (head G A cross O F e)).physical) from rfl,recover,recover]
    exact edge' G A cross e.val
  refine ⟨S,fun x => (align S (fun e => tail G A cross O F e=x) _ _).trans
    ((count _ x).trans ((bal x).trans ((count _ x).symm.trans (align S (fun e => head G A cross O F e=x) _ _)))),?_,?_⟩
  · intro e he d hd eq
    exact Subtype.ext (physical_injective G ((pr e).symm.trans (eq.trans (pr d))))
  · ext x
    constructor
    · rintro ⟨e,he,rfl⟩
      exact ⟨e.val,(rep e).mp he,(pr e).symm⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨a,sub ha⟩,(rep _).mpr ha,pr _⟩

end Overfull.BipartiteAbsorberInput
