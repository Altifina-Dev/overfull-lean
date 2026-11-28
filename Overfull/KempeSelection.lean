import Overfull.PaletteBounds
import Overfull.SignedPairing

/-! Recolouring a selected family of alternating paths on the actual graph.
At a vertex covered by both colours the two incident edges must be switched
together. The construction uses separate labels for those vertices. -/

namespace Overfull.KempeSelection
open Finset SimpleGraph SignedTrail
variable {V C : Type*} [DecidableEq C] {G : SimpleGraph V}

def hit (f : G.lineGraph.Coloring C) (v : V) (c : C) : Prop :=
  ∃ e : G.edgeSet, v ∈ e.val ∧ f e=c

omit [DecidableEq C] in
private theorem edge_unique (f : G.lineGraph.Coloring C) {v : V} {e e' : G.edgeSet}
    (he : v ∈ e.val) (he' : v ∈ e'.val) (same : f e=f e') : e=e' := by
  by_contra ne
  exact f.valid (lineGraph_adj_iff_exists.mpr ⟨ne,v,he,he'⟩) same

omit [DecidableEq C] in
def active (f : G.lineGraph.Coloring C) (a b : C) (e : G.edgeSet) : Prop := f e=a ∨ f e=b

/-- Switching a set of two-coloured edges which agrees on every pair of
incident active edges is a proper edge colouring. -/
private theorem valid_switch (f : G.lineGraph.Coloring C) (a b : C) (T : Finset G.edgeSet)
    (agree : ∀ v e e', v ∈ (e : G.edgeSet).val → v ∈ (e' : G.edgeSet).val →
      active f a b e → active f a b e' → (e ∈ T ↔ e' ∈ T)) (color : G.edgeSet → C)
    (chosen : ∀ e ∈ T, color e=Equiv.swap a b (f e)) (kept : ∀ e ∉ T, color e=f e) :
    ∀ {e e'}, G.lineGraph.Adj e e' → color e ≠ color e' := by
  classical
  have col (e) : color e = if e ∈ T then Equiv.swap a b (f e) else f e := by
    split <;> first | apply chosen _ (by assumption) | apply kept _ (by assumption)
  intro e e' adj same
  obtain ⟨ne,v,he,hf⟩ := lineGraph_adj_iff_exists.mp adj
  have old := f.valid (lineGraph_adj_iff_exists.mpr ⟨ne,v,he,hf⟩)
  have inside (x : G.edgeSet) (hx : active f a b x) : color x=a ∨ color x=b := by
    rw [col]
    rcases hx with hx|hx <;> by_cases sel : x ∈ T <;> simp [hx,sel]
  by_cases ae : active f a b e
  · by_cases af : active f a b e'
    · have eq := agree v e e' he hf ae af
      by_cases h : e ∈ T
      · exact old ((Equiv.swap a b).injective (by simpa only [chosen e h,chosen e' (eq.mp h)] using same))
      · exact old (by simpa only [kept e h,kept e' (mt eq.mpr h)] using same)
    · have avoid : f e' ≠ a ∧ f e' ≠ b := not_or.mp af
      have untouched : color e'=f e' := by simp [col,Equiv.swap_apply_of_ne_of_ne avoid.1 avoid.2]
      apply af
      change f e'=a ∨ f e'=b
      rw [← same.trans untouched]
      exact inside e ae
  · have avoid : f e ≠ a ∧ f e ≠ b := not_or.mp ae
    have untouched : color e=f e := by simp [col,Equiv.swap_apply_of_ne_of_ne avoid.1 avoid.2]
    by_cases af : active f a b e'
    · apply ae
      change f e=a ∨ f e=b
      rw [← same.symm.trans untouched]
      exact inside e' af
    · have av : f e' ≠ a ∧ f e' ≠ b := not_or.mp af
      exact old (by simpa [col,Equiv.swap_apply_of_ne_of_ne avoid.1 avoid.2,
        Equiv.swap_apply_of_ne_of_ne av.1 av.2] using same)

omit [DecidableEq C] in
def edgeOf (r : G.Dart) : G.edgeSet := ⟨r.edge,r.edge_mem⟩

omit [DecidableEq C] in
theorem reverse_edge (r : G.Dart) : edgeOf r.symm=edgeOf r := Subtype.ext r.edge_symm

abbrev End (f : G.lineGraph.Coloring C) (a b : C) := {r : G.Dart // active f a b (edgeOf r)}

def reverse (f : G.lineGraph.Coloring C) (a b : C) (x : End f a b) : End f a b :=
  ⟨x.val.symm,by rw [reverse_edge]; exact x.property⟩

omit [DecidableEq C] in
theorem reverse_inv (f : G.lineGraph.Coloring C) (a b : C) : Function.Involutive (reverse f a b) :=
  fun x => Subtype.ext x.val.symm_symm

omit [DecidableEq C] in
theorem reverse_free (f : G.lineGraph.Coloring C) (a b : C) (x : End f a b) : reverse f a b x≠x :=
  fun eq => x.val.symm_ne (congrArg Subtype.val eq)

private theorem same_edge (p q : G.Dart) (eq : edgeOf p=edgeOf q) : p=q ∨ p=q.symm := by
  rcases p with ⟨⟨a,b⟩,hp⟩
  rcases q with ⟨⟨u,v⟩,hq⟩
  obtain h|h := Sym2.eq_iff.mp (congrArg Subtype.val eq)
  · exact Or.inl (Dart.ext _ _ (Prod.ext h.1 h.2))
  · exact Or.inr (Dart.ext _ _ (Prod.ext h.1 h.2))

private theorem point_end (e : G.edgeSet) (v : V) (mem : v ∈ e.val) :
    ∃ x : G.Dart, x.toProd.1=v ∧ edgeOf x=e := by
  obtain ⟨u,hu⟩ := Sym2.mem_iff_exists.mp mem
  have adj : G.Adj v u := G.mem_edgeSet.mp (hu ▸ e.property)
  exact ⟨⟨(v,u),adj⟩,rfl,Subtype.ext hu.symm⟩

/-- If both colours occur at v, the vertex v is given its own label. A
switch that meets that label an even number of times then switches both
edges or neither. -/
noncomputable def label {L : Type*} (f : G.lineGraph.Coloring C) (a b : C)
    (lab : V → L) (x : End f a b) : V ⊕ L := by
  classical
  let v := x.val.toProd.1
  exact if hit f v a ∧ hit f v b then .inl v else .inr (lab v)

omit [DecidableEq C] in
private theorem one_end (f : G.lineGraph.Coloring C) (p q : G.Dart)
    (same : p.toProd.1=q.toProd.1) (sameColor : f (edgeOf p)=f (edgeOf q)) : p=q := by
  have ep : p.toProd.1 ∈ (edgeOf p).val := Sym2.mem_mk_left ..
  have eq : p.toProd.1 ∈ (edgeOf q).val := same ▸ (Sym2.mem_mk_left ..)
  obtain e|e := same_edge p q (edge_unique f ep eq sameColor)
  · exact e
  · have bad := q.fst_ne_snd
    exact (bad (same.symm.trans (congrArg (fun r : G.Dart => r.toProd.1) e))).elim

omit [DecidableEq C] in
theorem closed_at_double {L : Type*} [DecidableEq L] [DecidableEq V]
    (f : G.lineGraph.Coloring C) (a b : C) (lab : V → L) (S : Finset (End f a b))
    (parity : ∀ v, Even (S.filter (fun x => label f a b lab x=.inl v)).card)
    (p q : End f a b) (same : p.val.toProd.1=q.val.toProd.1)
    (pA : f (edgeOf p.val)=a) (qB : f (edgeOf q.val)=b) : p ∈ S ↔ q ∈ S := by
  classical
  let v := p.val.toProd.1
  have hitA : hit f v a := ⟨edgeOf p.val,Sym2.mem_mk_left ..,pA⟩
  have hitB : hit f v b := ⟨edgeOf q.val,by change p.val.toProd.1 ∈ _; rw [same]; exact Sym2.mem_mk_left ..,qB⟩
  let members := S.filter (fun x => label f a b lab x=.inl v)
  have labelI (z : End f a b) : label f a b lab z=.inl v ↔ z.val.toProd.1=v := by
    by_cases eq : z.val.toProd.1=v
    · simp [label,eq,hitA,hitB]
    · simp [label,eq]; split <;> simp_all
  have onlyTwo {z : End f a b} (hz : z ∈ members) : z=p ∨ z=q := by
    have fst := (labelI z).mp (mem_filter.mp hz).2
    obtain za|zb := z.property
    · exact Or.inl (Subtype.ext (one_end f _ _ fst (za.trans pA.symm)))
    · exact Or.inr (Subtype.ext (one_end f _ _ (fst.trans same) (zb.trans qB.symm)))
  have pp : p ∈ members ↔ p ∈ S := by simp [members,labelI,v]
  have qq : q ∈ members ↔ q ∈ S := by simp only [members,mem_filter,labelI,show q.val.toProd.1=v from same.symm,and_true]
  obtain ⟨k,hk⟩ := parity v
  change members.card=k+k at hk
  have pair (u v' : End f a b) (yes : u ∈ members) (no : v' ∉ members)
      (cover : ∀ z ∈ members, z=u ∨ z=v') : False := by
    have only : members={u} := by ext z; simp only [mem_singleton]; exact ⟨fun hz => (cover z hz).resolve_right (fun h => no (h ▸ hz)),fun eq => eq ▸ yes⟩
    rw [only,card_singleton] at hk
    omega
  rw [← pp,← qq]
  exact ⟨fun hp => by by_contra hn; exact pair p q hp hn (fun _ => onlyTwo),
    fun hq => by by_contra hn; exact pair q p hq hn (fun _ hz => (onlyTwo hz).symm)⟩

def chosenEdges [DecidableEq V] {f : G.lineGraph.Coloring C} {a b : C}
    (S : Finset (End f a b)) : Finset G.edgeSet :=
  S.image (fun z => edgeOf z.val)

def switchedValue [DecidableEq V] (f : G.lineGraph.Coloring C) (a b : C)
    (S : Finset (End f a b)) (e : G.edgeSet) : C :=
  if e ∈ chosenEdges S then Equiv.swap a b (f e) else f e

theorem proper_switch {L : Type*} [DecidableEq L] [DecidableEq V] (f : G.lineGraph.Coloring C)
    (a b : C) (lab : V → L) (S : Finset (End f a b)) (closed : ∀ x ∈ S, reverse f a b x ∈ S)
    (parity : ∀ v, Even (S.filter (fun x => label f a b lab x=.inl v)).card) :
    ∃ f' : G.lineGraph.Coloring C, ∀ e : G.edgeSet, f' e = switchedValue f a b S e := by
  classical
  let T := chosenEdges S
  have mem (z : End f a b) : edgeOf z.val ∈ T ↔ z ∈ S := by
    constructor
    · intro hz
      obtain ⟨y,hy,ye⟩ := mem_image.mp (show _ ∈ S.image (fun z => edgeOf z.val) from hz)
      obtain eq|eq := same_edge y.val z.val ye
      · exact (Subtype.ext eq : y=z) ▸ hy
      · have q : reverse f a b y=z := Subtype.ext (by simp [reverse,eq])
        exact q ▸ closed y hy
    · exact mem_image_of_mem _
  have agree v e e' (he : v ∈ (e:G.edgeSet).val) (hf : v ∈ (e':G.edgeSet).val)
      (ae : active f a b e) (af : active f a b e') : e ∈ T ↔ e' ∈ T := by
    obtain ⟨x,hx,ex⟩ := point_end e v he
    obtain ⟨y,hy,ey⟩ := point_end e' v hf
    let p : End f a b := ⟨x,ex ▸ ae⟩
    let q : End f a b := ⟨y,ey ▸ af⟩
    have same : p.val.toProd.1=q.val.toProd.1 := hx.trans hy.symm
    have px : edgeOf p.val=e := ex
    have qy : edgeOf q.val=e' := ey
    by_cases h : f e=f e'
    · rw [edge_unique f he hf h]
    rw [← px,← qy,mem,mem]
    rcases ae with pa|pb <;> rcases af with qa|qb
    · exact (h (pa.trans qa.symm)).elim
    · exact closed_at_double f a b lab S parity p q same (px ▸ pa) (qy ▸ qb)
    · exact (closed_at_double f a b lab S parity q p same.symm (qy ▸ qa) (px ▸ pb)).symm
    · exact (h (pb.trans qb.symm)).elim
  let color := switchedValue f a b S
  refine ⟨Coloring.mk color (fun {_ _} adj => valid_switch f a b T agree color ?_ ?_ adj), fun _ => rfl⟩
  · intro e he
    simp only [color, switchedValue, show e ∈ chosenEdges S from he, ite_true]
  · intro e he
    simp only [color, switchedValue, show e ∉ chosenEdges S from he, ite_false]

end Overfull.KempeSelection
