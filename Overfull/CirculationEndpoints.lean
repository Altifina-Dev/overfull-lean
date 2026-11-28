import Overfull.FormalCirculation

/-! Endpoints of the private copies in the distributed circulation family. -/

namespace Overfull.FormalCirculation
namespace Endpoints

open Overfull.Cube
variable {V E : Type} {k r : ℕ}

abbrev Vertex (V : Type) (k r : ℕ) := V ⊕ (Point k ⊕ Label r)

private def old (v : V) : Vertex V k r := .inl v
private def point (p : Point k) : Vertex V k r := .inr (.inl p)
private def label (a : Label r) : Vertex V k r := .inr (.inr a)

private theorem flip_twice (t : Time k) (p : Point k) : flip k t (flip k t p)=p :=
  schedule_involutive k _ (List.getElem_mem t.isLt) p

private theorem schedule_moves (n : ℕ) (f : Point n → Point n) (hf : f ∈ schedule n) :
    ∀ p, f p ≠ p := by
  induction n with
  | zero => simp [schedule] at hf
  | succ n ih =>
    have step {U : Type} (ops : List (U → U)) (all : ∀ h ∈ ops, ∀ u, h u ≠ u)
        (g : U ⊕ U → U ⊕ U)
        (hg : g ∈ (Sum.elim Sum.inr Sum.inl) ::
          ((ops.map fun h => Sum.map h h) ++ [Sum.elim Sum.inr Sum.inl])) :
        ∀ u, g u ≠ u := by
      simp only [List.mem_cons,List.mem_append,List.mem_map,List.not_mem_nil,or_false] at hg
      rcases hg with rfl | ⟨h,hh,rfl⟩ | rfl
      · rintro (u | u) <;> simp
      · rintro (u | u) <;> simp [all h hh u]
      · rintro (u | u) <;> simp
    exact step _ ih f hf

private theorem flip_ne (t : Time k) (p : Point k) : flip k t p ≠ p :=
  schedule_moves k _ (List.getElem_mem t.isLt) p

/-- The positive direction of each link is fixed before any pieces are selected. -/
def linkEnds (g : V → Point k) : Link V k r → Vertex V k r × Vertex V k r
  | .inl (v,a) => (old v,label a)
  | .inr (.inl v) => (old v,point (g v))
  | .inr (.inr (.inl (p,a))) => (point p,label a)
  | .inr (.inr (.inr q)) => (point q.val.2,point (flip k q.val.1 q.val.2))

def orient {U : Type*} (ends : U × U) (b : Bool) :=
  if b then ends.swap else ends

private theorem endpoints_ne (g : V → Point k) (l : Link V k r) :
    (linkEnds g l).1 ≠ (linkEnds g l).2 := by
  rcases l with (⟨v,a⟩ | v | ⟨p,a⟩ | q)
  · exact Sum.inl_ne_inr
  · exact Sum.inl_ne_inr
  · simp [linkEnds,point,label]
  · simpa [linkEnds,point] using (flip_ne q.val.1 q.val.2).symm

variable (tail head : E → V) (g : V → Point k) (color : E → Fin r)

abbrev Raw := E ⊕ ((l : Link V k r) × (b : Bool) × Token k r tail head g color l b)

private def names : Raw tail head g color → Triangle E k r
  | .inl e => .inl (e,0)
  | .inr ⟨l,b,z⟩ => owner k r tail head g color l b z

private def incidence : Raw tail head g color → Vertex V k r × Vertex V k r
  | .inl e => (old (tail e),old (head e))
  | .inr ⟨l,b,_⟩ => orient (linkEnds g l) b

/-- The directed base and apex of each request or cube-move triangle. -/
def vertices : Triangle E k r → (Vertex V k r × Vertex V k r) × Vertex V k r
  | .inl (e,0) => ((old (tail e),old (head e)),label (.inl (color e)))
  | .inl (e,1) => ((old (head e),point (g (head e))),label (.inl (color e)))
  | .inl (e,_) => ((point (g (tail e)),old (tail e)),label (.inl (color e)))
  | .inr (t,p,a) => ((point p,point (flip k t p)),label a)

/-- The base, ascending side, and returning side in directed cyclic order. -/
def cycleEdge {U : Type*} (vs : (U × U) × U) : Fin 3 → U × U
  | 0 => vs.1
  | 1 => (vs.1.2,vs.2)
  | _ => (vs.2,vs.1.1)

private def pos : (l : Link V k r) → (b : Bool) → Token k r tail head g color l b → Fin 3
  | .inl (_,_), false, .inl _ => 1
  | .inl (_,_), false, .inr _ => 1
  | .inl (_,_), true, .inl _ => 2
  | .inl (_,_), true, .inr _ => 2
  | .inr (.inl _), _, _ => 0
  | .inr (.inr (.inl (_,_))), false, _ => 1
  | .inr (.inr (.inl (_,_))), true, _ => 2
  | .inr (.inr (.inr _)), _, _ => 0

private def side : Raw tail head g color → Fin 3
  | .inl _ => 0
  | .inr ⟨l,b,z⟩ => pos tail head g color l b z

private theorem endpoint_of_raw (s : Raw tail head g color) :
    incidence tail head g color s =
      cycleEdge (vertices tail head g color (names tail head g color s)) (side tail head g color s) := by
  rcases s with e | ⟨l,b,z⟩
  · rfl
  rcases l with (⟨v,a⟩ | v | ⟨p,a⟩ | q) <;> cases b
  · rcases z with ⟨e,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ <;> rfl
  · rcases z with ⟨e,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ <;> rfl
  · obtain ⟨e,rfl⟩ := z; rfl
  · obtain ⟨e,rfl⟩ := z; rfl
  · rcases z with ⟨e,rfl,rfl⟩ | t
    · rfl
    · change (point p,label a) = (point (flip k t (flip k t p)),label a)
      rw [flip_twice]
  · rcases z with ⟨e,rfl,rfl⟩ | t <;> rfl
  · rfl
  · change (point (flip k q.val.1 q.val.2),point q.val.2) =
      (point (flip k q.val.1 q.val.2),point (flip k q.val.1 (flip k q.val.1 q.val.2)))
    rw [flip_twice]

private noncomputable def index (p : Point k) := (Fintype.equivFin (Point k) p).val

private theorem index_ne (t : Time k) (p : Point k) : index p ≠ index (flip k t p) :=
  fun h => flip_ne t p ((Fintype.equivFin _).injective (Fin.ext h)).symm

private noncomputable def horizontal (t : Time k) (p : Point k) (a : Label r) :
    Raw tail head g color := by
  classical
  by_cases lt : index p < index (flip k t p)
  · exact .inr ⟨.inr (.inr (.inr ⟨(t,p),lt⟩)),false,a⟩
  · have back : index (flip k t p) < index (flip k t (flip k t p)) := by
      rw [flip_twice]
      have := index_ne t p
      omega
    exact .inr ⟨.inr (.inr (.inr ⟨(t,flip k t p),back⟩)),true,a⟩

private noncomputable def arc : Triangle E k r → Fin 3 → Raw tail head g color
  | .inl (e,0), 0 => .inl e
  | .inl (e,0), 1 => .inr ⟨.inl (head e,.inl (color e)),false,.inl ⟨e,rfl,rfl⟩⟩
  | .inl (e,0), _ => .inr ⟨.inl (tail e,.inl (color e)),true,.inr ⟨e,rfl,rfl⟩⟩
  | .inl (e,1), 0 => .inr ⟨.inr (.inl (head e)),false,⟨e,rfl⟩⟩
  | .inl (e,1), 1 => .inr ⟨.inr (.inr (.inl (g (head e),.inl (color e)))),false,.inl ⟨e,rfl,rfl⟩⟩
  | .inl (e,1), _ => .inr ⟨.inl (head e,.inl (color e)),true,.inl ⟨e,rfl,rfl⟩⟩
  | .inl (e,_), 0 => .inr ⟨.inr (.inl (tail e)),true,⟨e,rfl⟩⟩
  | .inl (e,_), 1 => .inr ⟨.inl (tail e,.inl (color e)),false,.inr ⟨e,rfl,rfl⟩⟩
  | .inl (e,_), _ => .inr ⟨.inr (.inr (.inl (g (tail e),.inl (color e)))),true,.inl ⟨e,rfl,rfl⟩⟩
  | .inr (t,p,a), 0 => horizontal tail head g color t p a
  | .inr (t,p,a), 1 => .inr ⟨.inr (.inr (.inl (flip k t p,a))),false,.inr t⟩
  | .inr (t,p,a), _ => .inr ⟨.inr (.inr (.inl (p,a))),true,.inr t⟩

private theorem arc_names (tri : Triangle E k r) (i : Fin 3) :
    names tail head g color (arc tail head g color tri i) = tri ∧
      side tail head g color (arc tail head g color tri i) = i := by
  rcases tri with ⟨e,j⟩ | ⟨t,p,a⟩
  · fin_cases i <;> fin_cases j <;> exact ⟨rfl,rfl⟩
  · fin_cases i
    · change names tail head g color (horizontal tail head g color t p a)=_ ∧
        side tail head g color (horizontal tail head g color t p a)=_
      unfold horizontal
      split
      · exact ⟨rfl,rfl⟩
      · exact ⟨by simp [names,owner,flip_twice],rfl⟩
    · exact ⟨by simp [arc,names,owner,flip_twice],rfl⟩
    · exact ⟨rfl,rfl⟩

private theorem arc_reconstruct (s : Raw tail head g color) :
    arc tail head g color (names tail head g color s) (side tail head g color s)=s := by
  rcases s with e | ⟨l,b,z⟩
  · rfl
  rcases l with (⟨v,a⟩ | v | ⟨p,a⟩ | ⟨⟨t,p⟩,h⟩) <;> cases b
  · rcases z with ⟨e,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ <;> rfl
  · rcases z with ⟨e,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ <;> rfl
  · obtain ⟨e,rfl⟩ := z; rfl
  · obtain ⟨e,rfl⟩ := z; rfl
  · rcases z with ⟨e,rfl,rfl⟩ | t
    · rfl
    · change (Sum.inr ⟨Sum.inr (.inr (.inl (flip k t (flip k t p),a))),false,.inr t⟩ : Raw tail head g color) = _
      rw [flip_twice]
  · rcases z with ⟨e,rfl,rfl⟩ | t <;> rfl
  · change horizontal tail head g color t p z=_
    have hp : index p < index (flip k t p) := h
    simp [horizontal,hp]
  · change horizontal tail head g color t (flip k t p) z=_
    have hp : ¬index (flip k t p) < index p := Nat.not_lt_of_ge (show index p ≤ index (flip k t p) from Nat.le_of_lt h)
    simp [horizontal,flip_twice,hp]
    rfl


variable [Fintype E]

abbrev Edge := E ⊕ Copies (height k r tail head g color)

/-- All intermediate slots run parallel or antiparallel to the same physical
link as its two boundary layers. -/
def edgeEnds : Edge tail head g color → Vertex V k r × Vertex V k r
  | .inl e => (old (tail e),old (head e))
  | .inr ⟨l,.inl _⟩ => linkEnds g l.val
  | .inr ⟨l,.inr _⟩ => (linkEnds g l.val).swap

private noncomputable def embedRaw : Raw tail head g color → Edge tail head g color
  | .inl e => .inl e
  | .inr ⟨l,false,z⟩ =>
    let pl : Present k r tail head g color := ⟨l,Or.inl ⟨z⟩⟩
    .inr ⟨pl,front _ (address k r tail head g color pl false z)⟩
  | .inr ⟨l,true,z⟩ =>
    let pl : Present k r tail head g color := ⟨l,Or.inr ⟨z⟩⟩
    .inr ⟨pl,back _ (address k r tail head g color pl true z)⟩

private theorem embed_geometry (s : Raw tail head g color) :
    edgeEnds tail head g color (embedRaw tail head g color s)=incidence tail head g color s := by
  rcases s with e | ⟨l,b,z⟩
  · rfl
  · cases b <;> rfl

private theorem embed_member (s : Raw tail head g color) : embedRaw tail head g color s ∈
    distributedTriangle k r tail head g color (names tail head g color s) := by
  rcases s with e | ⟨l,b,z⟩
  · rfl
  · cases b
    · exact Or.inl ⟨z,rfl,rfl⟩
    · exact Or.inr ⟨z,rfl,rfl⟩

private theorem from_member {tri : Triangle E k r} {e : Edge tail head g color}
    (mem : e ∈ distributedTriangle k r tail head g color tri) :
    ∃ s : Raw tail head g color, embedRaw tail head g color s=e ∧ names tail head g color s=tri := by
  rcases e with e | ⟨l,s⟩
  · exact ⟨.inl e,rfl,mem⟩
  · rcases mem with ⟨z,h,rfl⟩ | ⟨z,h,rfl⟩
    · exact ⟨.inr ⟨l.val,false,z⟩,rfl,h⟩
    · exact ⟨.inr ⟨l.val,true,z⟩,rfl,h⟩

omit [Fintype E] in
private theorem distinct_vertices (noLoop : ∀ e, tail e ≠ head e) (tri : Triangle E k r) :
    let vs := vertices tail head g color tri
    vs.1.1 ≠ vs.1.2 ∧ vs.1.2 ≠ vs.2 ∧ vs.2 ≠ vs.1.1 := by
  rcases tri with ⟨e,j⟩ | ⟨t,p,a⟩
  · fin_cases j <;> simp [vertices,old,point,label,noLoop]
  · simp [vertices,point,label,Ne.symm (flip_ne t p)]

/-- The three edges of the actual distributed piece, in directed cyclic
order. This also identifies the unique position of every member of the
piece, on the original or auxiliary edge type of the exact-cover theorem. -/
theorem directed_triangle (noLoop : ∀ e, tail e ≠ head e) (tri : Triangle E k r) :
    let vs := vertices tail head g color tri
    vs.1.1 ≠ vs.1.2 ∧ vs.1.2 ≠ vs.2 ∧ vs.2 ≠ vs.1.1 ∧
    ∃ edges : Fin 3 → Edge tail head g color, Function.Injective edges ∧
      (∀ e, e ∈ distributedTriangle k r tail head g color tri ↔ ∃ i, edges i=e) ∧
      (∀ i, edgeEnds tail head g color (edges i)=cycleEdge vs i) := by
  classical
  let edges i := embedRaw tail head g color (arc tail head g color tri i)
  have geometry i : edgeEnds tail head g color (edges i)=cycleEdge (vertices tail head g color tri) i := by
    rw [show edges i=embedRaw tail head g color (arc tail head g color tri i) from rfl,
      embed_geometry,endpoint_of_raw,(arc_names tail head g color tri i).1,(arc_names tail head g color tri i).2]
  obtain ⟨ab,bc,ca⟩ := distinct_vertices tail head g color noLoop tri
  refine ⟨ab,bc,ca,edges,?_,?_,geometry⟩
  · intro i j eq
    have he := (geometry i).symm.trans ((congrArg (edgeEnds tail head g color) eq).trans (geometry j))
    have eq' := congrArg Prod.fst he
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (ab eq').elim
      | exact (ab eq'.symm).elim
      | exact (bc eq').elim
      | exact (bc eq'.symm).elim
      | exact (ca eq').elim
      | exact (ca eq'.symm).elim
  · intro e
    constructor
    · intro mem
      obtain ⟨s,rfl,own⟩ := from_member tail head g color mem
      refine ⟨side tail head g color s,?_⟩
      dsimp only [edges]
      rw [← own]
      exact congrArg (embedRaw tail head g color) (arc_reconstruct tail head g color s)
    · rintro ⟨i,rfl⟩
      simpa only [(arc_names tail head g color tri i).1] using embed_member tail head g color (arc tail head g color tri i)

/-- Every switch in the fixed list uses exactly one arc in each direction
of a nonloop link. This includes unused local pairs and both transitions. -/
theorem directed_digon (d : Digons (height k r tail head g color)) :
    ∃ x y : Edge tail head g color, x ≠ y ∧
      (∀ e, e ∈ family (height k r tail head g color) (distributedTriangle k r tail head g color)
        (.inr d) ↔ e=x ∨ e=y) ∧
      edgeEnds tail head g color x=(edgeEnds tail head g color y).swap ∧
      (edgeEnds tail head g color x).1 ≠ (edgeEnds tail head g color x).2 := by
  obtain ⟨l,t⟩ := d
  let h := height k r tail head g color l
  let x : Edge tail head g color := .inr ⟨l,.inl t.forward⟩
  let y : Edge tail head g color := .inr ⟨l,.inr (t.backward (cubeFlip h))⟩
  refine ⟨x,y,?_,?_,rfl,endpoints_ne g l.val⟩
  · intro eq
    have port : (Sum.inl t.forward : Slot (lastStage h) (Point (h+1)))=.inr (t.backward (cubeFlip h)) :=
      (Sigma.mk.inj_iff.mp (Sum.inr.inj eq)).2 |> eq_of_heq
    cases port
  · intro e
    constructor
    · rintro ⟨(a | b),hit,rfl⟩
      · exact Or.inl (by change t.forward=a at hit; cases hit; rfl)
      · exact Or.inr (by change t.backward (cubeFlip h)=b at hit; cases hit; rfl)
    · rintro (rfl | rfl)
      · exact ⟨.inl t.forward,rfl,rfl⟩
      · exact ⟨.inr (t.backward (cubeFlip h)),rfl,rfl⟩

/-- Exactly the first request triangle contains an original arc. All switch
digons and both collateral request triangles contain auxiliary copies alone. -/
theorem old_arc_in_piece (e : E) (piece : Triangle E k r ⊕ Digons (height k r tail head g color)) :
    (Sum.inl e : Edge tail head g color) ∈
      family (height k r tail head g color) (distributedTriangle k r tail head g color) piece ↔
      piece=.inl (.inl (e,0)) := by
  rcases piece with tri | ⟨l,t⟩
  · exact ⟨fun h => congrArg Sum.inl (show (Sum.inl (e,0) : Triangle E k r)=tri from h).symm,
      fun h => (Sum.inl.inj h).symm⟩
  · simp [family]

/-- The old vertices, cube points, and label vertices are disjoint copies. -/
def isOld : Vertex V k r → Prop
  | .inl _ => True
  | .inr _ => False

omit [Fintype E] in
theorem old_triangle_vertices (tri : Triangle E k r) :
    let vs := vertices tail head g color tri
    ¬isOld vs.2 ∧ ((isOld vs.1.1 ∧ isOld vs.1.2) ↔ ∃ e, tri=.inl (e,0)) := by
  rcases tri with ⟨e,i⟩ | ⟨t,p,a⟩
  · fin_cases i <;> simp [vertices,old,point,label,isOld]
  · simp [vertices,point,label,isOld]

/-- Every auxiliary link has an auxiliary endpoint. The same endpoints are
used by the directed digons at every layer. -/
theorem link_touches_new (g : V → Point k) (l : Link V k r) :
    ¬isOld (linkEnds g l).2 := by
  rcases l with (⟨v,a⟩ | v | ⟨p,a⟩ | q) <;> exact id

end Endpoints
end Overfull.FormalCirculation
