import Overfull.V64Multigraph
import Overfull.SignedPairing

/-! Recoloring a selected family of two-colored alternating paths in a
multigraph with labeled edge copies. A dart is a copy together with one of
its two ends. At a vertex covered by both colors the two incident copies
must be switched together, so such a vertex receives a label of its own. -/

namespace Overfull.V64.Kempe

open Finset Overfull.SignedTrail
open scoped Classical

variable {V E C : Type*} {G : Multigraph V E}

/-- A proper coloring of the labeled copies, applied as a function. -/
structure Coloring (G : Multigraph V E) (C : Type*) where
  toFun : E → C
  proper : G.Proper toFun

instance : CoeFun (Coloring G C) (fun _ => E → C) := ⟨Coloring.toFun⟩

def hit (f : Coloring G C) (v : V) (c : C) : Prop :=
  ∃ e : E, G.Incident v e ∧ f e = c

theorem edge_unique (f : Coloring G C) {v : V} {e e' : E}
    (he : G.Incident v e) (he' : G.Incident v e') (same : f e = f e') : e = e' :=
  f.proper he he' same

def active (f : Coloring G C) (a b : C) (e : E) : Prop := f e = a ∨ f e = b

/-- Switching a set of two-colored copies which agrees on every pair of
incident active copies is a proper coloring. -/
private theorem valid_switch (f : Coloring G C) (a b : C) (T : Finset E)
    (agree : ∀ v e e', G.Incident v e → G.Incident v e' →
      active f a b e → active f a b e' → (e ∈ T ↔ e' ∈ T)) (color : E → C)
    (chosen : ∀ e ∈ T, color e = Equiv.swap a b (f e)) (kept : ∀ e ∉ T, color e = f e) :
    G.Proper color := by
  have col (e) : color e = if e ∈ T then Equiv.swap a b (f e) else f e := by
    split <;> first | apply chosen _ (by assumption) | apply kept _ (by assumption)
  intro v e e' he hf same
  by_contra ne
  have old : f e ≠ f e' := fun h => ne (f.proper he hf h)
  have inside (x : E) (hx : active f a b x) : color x = a ∨ color x = b := by
    rw [col]
    rcases hx with hx|hx <;> by_cases sel : x ∈ T <;> simp [hx,sel]
  by_cases ae : active f a b e
  · by_cases af : active f a b e'
    · have eq := agree v e e' he hf ae af
      by_cases h : e ∈ T
      · exact old ((Equiv.swap a b).injective (by simpa only [chosen e h,chosen e' (eq.mp h)] using same))
      · exact old (by simpa only [kept e h,kept e' (mt eq.mpr h)] using same)
    · have avoid : f e' ≠ a ∧ f e' ≠ b := not_or.mp af
      have untouched : color e' = f e' := by simp [col,Equiv.swap_apply_of_ne_of_ne avoid.1 avoid.2]
      apply af
      change f e' = a ∨ f e' = b
      rw [← same.trans untouched]
      exact inside e ae
  · have avoid : f e ≠ a ∧ f e ≠ b := not_or.mp ae
    have untouched : color e = f e := by simp [col,Equiv.swap_apply_of_ne_of_ne avoid.1 avoid.2]
    by_cases af : active f a b e'
    · apply ae
      change f e = a ∨ f e = b
      rw [← same.symm.trans untouched]
      exact inside e' af
    · have av : f e' ≠ a ∧ f e' ≠ b := not_or.mp af
      exact old (by simpa [col,Equiv.swap_apply_of_ne_of_ne avoid.1 avoid.2,
        Equiv.swap_apply_of_ne_of_ne av.1 av.2] using same)

/-- The end of a copy selected by the Boolean. -/
def start (G : Multigraph V E) (r : E × Bool) : V :=
  if r.2 then (G.ends r.1).2 else (G.ends r.1).1

def flip (r : E × Bool) : E × Bool := (r.1, !r.2)

theorem flip_flip (r : E × Bool) : flip (flip r) = r := by
  rcases r with ⟨e,b⟩
  cases b <;> rfl

theorem flip_ne (r : E × Bool) : flip r ≠ r := by
  rcases r with ⟨e,b⟩
  cases b <;> simp [flip]

theorem start_incident (G : Multigraph V E) (r : E × Bool) : G.Incident (start G r) r.1 := by
  rcases r with ⟨e,b⟩
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem start_flip_ne (G : Multigraph V E) (r : E × Bool) : start G (flip r) ≠ start G r := by
  rcases r with ⟨e,b⟩
  cases b
  · exact (G.loopless e).symm
  · exact G.loopless e

abbrev End (f : Coloring G C) (a b : C) := {r : E × Bool // active f a b r.1}

def reverse (f : Coloring G C) (a b : C) (x : End f a b) : End f a b :=
  ⟨flip x.val, x.property⟩

theorem reverse_inv (f : Coloring G C) (a b : C) : Function.Involutive (reverse f a b) :=
  fun x => Subtype.ext (flip_flip x.val)

theorem reverse_free (f : Coloring G C) (a b : C) (x : End f a b) : reverse f a b x ≠ x :=
  fun eq => flip_ne x.val (congrArg Subtype.val eq)

theorem same_edge (p q : E × Bool) (eq : p.1 = q.1) : p = q ∨ p = flip q := by
  rcases p with ⟨e,b⟩
  rcases q with ⟨e',b'⟩
  change e = e' at eq
  subst eq
  cases b <;> cases b' <;> simp [flip]

theorem point_end (e : E) (v : V) (mem : G.Incident v e) :
    ∃ x : E × Bool, start G x = v ∧ x.1 = e := by
  rcases mem with h | h
  · exact ⟨(e,false), h.symm, rfl⟩
  · exact ⟨(e,true), h.symm, rfl⟩

/-- If both colors occur at v, the vertex v is given its own label. A
switch that meets that label an even number of times then switches both
copies or neither. -/
noncomputable def label {L : Type*} (f : Coloring G C) (a b : C)
    (lab : V → L) (x : End f a b) : V ⊕ L :=
  if hit f (start G x.val) a ∧ hit f (start G x.val) b then .inl (start G x.val)
  else .inr (lab (start G x.val))

theorem one_end (f : Coloring G C) (p q : E × Bool)
    (same : start G p = start G q) (sameColor : f p.1 = f q.1) : p = q := by
  have ep := start_incident G p
  have eq : G.Incident (start G p) q.1 := by rw [same]; exact start_incident G q
  obtain e|e := same_edge p q (edge_unique f ep eq sameColor)
  · exact e
  · exact (start_flip_ne G q (by rw [← e]; exact same)).elim

theorem closed_at_double {L : Type*}
    (f : Coloring G C) (a b : C) (lab : V → L) (S : Finset (End f a b))
    (parity : ∀ v, Even (S.filter (fun x => label f a b lab x = .inl v)).card)
    (p q : End f a b) (same : start G p.val = start G q.val)
    (pA : f p.val.1 = a) (qB : f q.val.1 = b) : p ∈ S ↔ q ∈ S := by
  let v := start G p.val
  have hitA : hit f v a := ⟨p.val.1, start_incident G p.val, pA⟩
  have hitB : hit f v b := ⟨q.val.1, by
    change G.Incident (start G p.val) _
    rw [same]
    exact start_incident G q.val, qB⟩
  let members := S.filter (fun x => label f a b lab x = .inl v)
  have labelI (z : End f a b) : label f a b lab z = .inl v ↔ start G z.val = v := by
    unfold label
    split_ifs with both
    · exact ⟨fun h => Sum.inl.inj h, fun h => congrArg Sum.inl h⟩
    · constructor
      · intro h
        exact h.elim
      · intro h
        exact (both (by rw [h]; exact ⟨hitA,hitB⟩)).elim
  have onlyTwo {z : End f a b} (hz : z ∈ members) : z = p ∨ z = q := by
    have fst := (labelI z).mp (mem_filter.mp hz).2
    obtain za|zb := z.property
    · exact Or.inl (Subtype.ext (one_end f _ _ fst (za.trans pA.symm)))
    · exact Or.inr (Subtype.ext (one_end f _ _ (fst.trans same) (zb.trans qB.symm)))
  have pp : p ∈ members ↔ p ∈ S := by
    simp only [members,mem_filter,labelI,show start G p.val = v from rfl,and_true]
  have qq : q ∈ members ↔ q ∈ S := by
    simp only [members,mem_filter,labelI,show start G q.val = v from same.symm,and_true]
  obtain ⟨k,hk⟩ := parity v
  change members.card = k+k at hk
  have pair (u v' : End f a b) (yes : u ∈ members) (no : v' ∉ members)
      (cover : ∀ z ∈ members, z = u ∨ z = v') : False := by
    have only : members = {u} := by
      ext z
      simp only [mem_singleton]
      exact ⟨fun hz => (cover z hz).resolve_right (fun h => no (h ▸ hz)),fun eq => eq ▸ yes⟩
    rw [only,card_singleton] at hk
    omega
  rw [← pp,← qq]
  exact ⟨fun hp => by by_contra hn; exact pair p q hp hn (fun _ => onlyTwo),
    fun hq => by by_contra hn; exact pair q p hq hn (fun _ hz => (onlyTwo hz).symm)⟩

noncomputable def chosenEdges {f : Coloring G C} {a b : C}
    (S : Finset (End f a b)) : Finset E :=
  S.image (fun z => z.val.1)

noncomputable def switchedValue (f : Coloring G C) (a b : C)
    (S : Finset (End f a b)) (e : E) : C :=
  if e ∈ chosenEdges S then Equiv.swap a b (f e) else f e

theorem proper_switch {L : Type*} (f : Coloring G C)
    (a b : C) (lab : V → L) (S : Finset (End f a b)) (closed : ∀ x ∈ S, reverse f a b x ∈ S)
    (parity : ∀ v, Even (S.filter (fun x => label f a b lab x = .inl v)).card) :
    ∃ f' : Coloring G C, ∀ e : E, f' e = switchedValue f a b S e := by
  let T := chosenEdges S
  have mem (z : End f a b) : z.val.1 ∈ T ↔ z ∈ S := by
    constructor
    · intro hz
      obtain ⟨y,hy,ye⟩ := mem_image.mp (show _ ∈ S.image (fun z => z.val.1) from hz)
      obtain eq|eq := same_edge y.val z.val ye
      · exact (Subtype.ext eq : y = z) ▸ hy
      · have q : reverse f a b y = z := Subtype.ext (show flip y.val = z.val by rw [eq,flip_flip])
        exact q ▸ closed y hy
    · exact mem_image_of_mem _
  have agree v e e' (he : G.Incident v e) (hf : G.Incident v e')
      (ae : active f a b e) (af : active f a b e') : e ∈ T ↔ e' ∈ T := by
    obtain ⟨x,hx,ex⟩ := point_end e v he
    obtain ⟨y,hy,ey⟩ := point_end e' v hf
    let p : End f a b := ⟨x,ex ▸ ae⟩
    let q : End f a b := ⟨y,ey ▸ af⟩
    have same : start G p.val = start G q.val := hx.trans hy.symm
    have px : p.val.1 = e := ex
    have qy : q.val.1 = e' := ey
    by_cases h : f e = f e'
    · rw [edge_unique f he hf h]
    rw [← px,← qy,mem,mem]
    rcases ae with pa|pb <;> rcases af with qa|qb
    · exact (h (pa.trans qa.symm)).elim
    · exact closed_at_double f a b lab S parity p q same (px ▸ pa) (qy ▸ qb)
    · exact (closed_at_double f a b lab S parity q p same.symm (qy ▸ qa) (px ▸ pb)).symm
    · exact (h (pb.trans qb.symm)).elim
  let color := switchedValue f a b S
  refine ⟨⟨color, valid_switch f a b T agree color ?_ ?_⟩, fun _ => rfl⟩
  · intro e he
    simp only [color, switchedValue, show e ∈ chosenEdges S from he, ite_true]
  · intro e he
    simp only [color, switchedValue, show e ∉ chosenEdges S from he, ite_false]

end Overfull.V64.Kempe
