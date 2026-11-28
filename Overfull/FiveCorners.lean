import Overfull.FourLabel
import Overfull.FiveCornerTable

/-! The complete-support branch in the five-label argument. Parallel
multiplicities and the number of physical forbidden parts are unbounded. -/

namespace Overfull.FiveCorners

open Finset
open scoped Classical

abbrev L := Fin 5

structure Banks (E P : Type*) where
  bank : L → L → Finset E
  symm : ∀ x y, bank x y = bank y x
  diag : ∀ x, bank x x = ∅
  part : L → E → P

variable {E P : Type*} (G : Banks E P)

def uniform (v u : L) := ∀ e ∈ G.bank v u, ∀ f ∈ G.bank v u, G.part v e=G.part v f
def inPart (v u : L) (p : P) := ∀ e ∈ G.bank v u, G.part v e=p
def corner (v x y : L) := ∃ p, inPart G v x p ∧ inPart G v y p

private theorem corner_symm (v x y : L) : corner G v x y ↔ corner G v y x := by
  constructor <;> rintro ⟨p,h,j⟩ <;> exact ⟨p,j,h⟩

private theorem corner_part {v u x y : L} (non : (G.bank v u).Nonempty) :
    corner G v u x → corner G v u y → ∃ p, inPart G v u p ∧ inPart G v x p ∧ inPart G v y p := by
  rintro ⟨p,hu,hx⟩ ⟨q,hu',hy⟩
  obtain ⟨a,ha⟩ := non
  obtain rfl : p=q := (hu a ha).symm.trans (hu' a ha)
  exact ⟨p,hu,hx,hy⟩

def mass (v u : L) := (G.bank v u).card
def degree (v : L) := ∑ u, mass G v u
noncomputable def partMass (v u : L) (p : P) :=
  ((G.bank v u).filter (fun e => G.part v e=p)).card

/-- Only singleton-cut bounds and the absence of a compatible short circuit
are used after all ten parallel classes have been shown nonempty. -/
structure Terminal : Prop where
  support : ∀ v u, v≠u → (G.bank v u).Nonempty
  localBound : ∀ v p, 2*(∑ u, partMass G v u p) ≤ degree G v
  foreign : ∀ v u, v≠u → uniform G u v → 2*mass G v u < degree G v
  noDigon : ∀ v u e f, e∈G.bank v u → f∈G.bank v u →
    G.part v e=G.part v f ∨ G.part u e=G.part u f
  noTriangle : ∀ v u w, v≠u → u≠w → w≠v → ∀ e∈G.bank v u, ∀ f∈G.bank u w, ∀ j∈G.bank w v,
    ¬ (G.part v e≠G.part v j ∧ G.part u e≠G.part u f ∧ G.part w f≠G.part w j)

private theorem one_end (h : Terminal G) (v u : L) : uniform G v u ∨ uniform G u v := by
  let D := ↥(G.bank v u)
  rcases CircuitReduction.constant_at_one_end (fun e : D => G.part v e.val)
    (fun e : D => G.part u e.val) (fun e f => h.noDigon v u _ _ e.property f.property) with hl | hr
  · exact Or.inl (fun e he f hf => hl ⟨e,he⟩ ⟨f,hf⟩)
  · apply Or.inr
    intro e he f hf
    rw [← G.symm v u] at he hf
    exact hr ⟨e,he⟩ ⟨f,hf⟩

private theorem part_copies {v u : L} {p : P} (all : inPart G v u p) :
    partMass G v u p = mass G v u := by simp [partMass,mass,filter_eq_self.mpr all]

private theorem occupied (h : Terminal G) (v : L) : 0<degree G v := by
  let j := v+1
  have diff : ∀ t : L, t≠t+1 := by decide
  exact (card_pos.mpr (h.support _ _ (diff v))).trans_le
    (single_le_sum (f := mass G v) (fun _ _ => Nat.zero_le _) (mem_univ j))

private theorem only_three (h : Terminal G) (v : L) (p : P) :
    ¬∀ u, v≠u → inPart G v u p := by
  intro all
  have eq : degree G v=∑ u, partMass G v u p := by
    apply sum_congr rfl
    intro u _
    by_cases same : v=u
    · subst u; simp [partMass,mass,G.diag]
    · exact (part_copies G (all u same)).symm
  have lp := h.localBound v p
  have hp := occupied G h v
  omega

/-- If one forbidden part contains every class at v except the class to u,
the omitted class is constant at v and varies at u. This conclusion follows
from the singleton cuts even with arbitrarily many parallel copies. -/
theorem excluded_varies (h : Terminal G) {v u : L} (vu : v≠u) {p : P}
    (others : ∀ j, j≠v → j≠u → inPart G v j p) :
    uniform G v u ∧ ¬uniform G u v := by
  have same (j) (ju : j≠u) : partMass G v j p=mass G v j := by
    by_cases jv : j=v
    · subst j; simp [partMass,mass,G.diag]
    · exact part_copies G (others j jv ju)
  have total : degree G v = mass G v u + ∑ j ∈ univ.erase u, mass G v j :=
    (add_sum_erase _ _ (mem_univ u)).symm
  have rest : ∑ j ∈ univ.erase u, mass G v j ≤ ∑ j, partMass G v j p := by
    calc
      _ = ∑ j ∈ univ.erase u, partMass G v j p :=
        sum_congr rfl (fun j hj => (same j (mem_erase.mp hj).1).symm)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have cap := h.localBound v p
  have outside : ¬uniform G u v := fun hz => by have := h.foreign v u vu hz; omega
  exact ⟨(one_end G h v u).resolve_right outside,outside⟩

private theorem to_part {v x y : L} (non : (G.bank v x).Nonempty) (non' : (G.bank v y).Nonempty)
    (b : CircuitReduction.Blocked (fun e : G.bank v x => G.part v e.val) (fun e : G.bank v y => G.part v e.val)) :
    corner G v x y := by
  obtain ⟨a,ha⟩ := non
  obtain ⟨b',hb⟩ := non'
  exact ⟨G.part v a,fun t ht => (b ⟨t,ht⟩ ⟨b',hb⟩).trans (b ⟨a,ha⟩ ⟨b',hb⟩).symm,
    fun t ht => (b ⟨a,ha⟩ ⟨t,ht⟩).symm⟩

private theorem one_blocked (h : Terminal G) {v u w : L} (vu : v≠u) (uw : u≠w) (wv : w≠v) :
    corner G v u w ∨ corner G u v w ∨ corner G w v u := by
  let A := ↥(G.bank v u)
  let B := ↥(G.bank u w)
  let C := ↥(G.bank w v)
  let ap (a : A) := G.part v a.val
  let aq (a : A) := G.part u a.val
  let bq (a : B) := G.part u a.val
  let br (a : B) := G.part w a.val
  let cr (a : C) := G.part w a.val
  let cp (a : C) := G.part v a.val
  have none := mt (CircuitReduction.triangle_iff ap aq bq br cr cp
    (fun e f => h.noDigon v u _ _ e.property f.property)
    (fun e f => h.noDigon u w _ _ e.property f.property)
    (fun e f => h.noDigon w v _ _ e.property f.property)).mpr
    (fun ⟨e,f,j,ev,eu,ew⟩ => h.noTriangle v u w vu uw wv e e.property f f.property j j.property ⟨ev,eu,ew⟩)
  by_cases x : CircuitReduction.Blocked ap cp
  · have eq := G.symm w v
    exact Or.inl (to_part G (h.support _ _ vu) (h.support _ _ wv.symm) (by
      intro a b
      exact x a ⟨b.val,by rw [eq]; exact b.property⟩))
  by_cases y : CircuitReduction.Blocked aq bq
  · exact Or.inr (Or.inl (to_part G (h.support _ _ vu.symm) (h.support _ _ uw) (by
      intro a b
      exact y ⟨a.val,by rw [G.symm v u]; exact a.property⟩ b)))
  have z : CircuitReduction.Blocked br cr := by_contra fun hz => none ⟨x,y,hz⟩
  exact Or.inr (Or.inr (to_part G (h.support _ _ wv) (h.support _ _ uw.symm) (by
    intro a b
    exact (z ⟨b.val,by rw [G.symm u w]; exact b.property⟩ a).symm)))


/-- A single forbidden part accounts for a triangle of blocked neighbor
pairs. These three relations form an equivalence relation off the diagonal. -/
private def coherent (a b c : Prop) : Prop :=
  (a → b → c) ∧ (a → c → b) ∧ (b → c → a)

abbrev Five (v u x y z : L) : Prop := [v,u,x,y,z].Nodup
private theorem exhaustive : ∀ (v u x y z : L), Five v u x y z → ∀ j,
    j=v ∨ j=u ∨ j=x ∨ j=y ∨ j=z := by unfold Five; decide

private theorem transitive (h : Terminal G) (v x y z : L) (vx : v ≠ x) (vy : v ≠ y) (vz : v ≠ z) :
    coherent (corner G v x y) (corner G v x z) (corner G v y z) := by
  have go {a b c : L} (va : v≠a) (ab : corner G v a b) (ac : corner G v a c) :
      corner G v b c := by
    obtain ⟨p,_,pb,pc⟩ := corner_part G (h.support _ _ va) ab ac
    exact ⟨p,pb,pc⟩
  exact ⟨fun a b => go vx a b,
    fun a c => go vy ((corner_symm G _ _ _).mp a) c,
    fun b c => go vz ((corner_symm G _ _ _).mp b) ((corner_symm G _ _ _).mp c)⟩

private theorem no_row_four (h : Terminal G) {v a b c d : L} (five : Five v a b c d)
    (ha : corner G v a b) (hb : corner G v a c) (hc : corner G v a d) : False := by
  have va : v≠a := by simp [Five,List.nodup_cons] at five; tauto
  obtain ⟨p,aa,ab,ac⟩ := corner_part G (h.support _ _ va) ha hb
  obtain ⟨q,qa,qd⟩ := hc
  obtain ⟨s,hs⟩ := h.support _ _ va
  obtain rfl : q=p := (qa s hs).symm.trans (aa s hs)
  apply only_three G h v q
  intro j ne
  rcases exhaustive _ _ _ _ _ five j with rfl | rfl | rfl | rfl | rfl
  · exact (ne rfl).elim
  · exact aa
  · exact ab
  · exact ac
  · exact qd

private def guard (C : L → L → L → Prop) (v u x y z : L) : Prop :=
  C v x y → C v x z → ¬C u v x ∧ ¬C u v y ∧ ¬C u v z ∧ ¬(C u x y ∧ C u x z)

private theorem guard_of (h : Terminal G) {v u x y z : L} (five : Five v u x y z) :
    guard (corner G) v u x y z := by
  have dis : v≠u ∧ v≠x ∧ u≠x := by simp [Five,List.nodup_cons] at five; tauto
  have whole {w : L} (wv : w≠v) (wu : w≠u) : w=x ∨ w=y ∨ w=z := by
    rcases exhaustive _ _ _ _ _ five w with q | q | rest <;> tauto
  intro xy xz
  obtain ⟨p,px,py,pz⟩ := corner_part G (h.support _ _ dis.2.1) xy xz
  obtain ⟨own,far⟩ := excluded_varies G h dis.1 (p := p) (fun w wv wu => by
    rcases whole wv wu with rfl | rfl | rfl <;> assumption)
  have isolated (w : L) : ¬corner G u v w := by
    rintro ⟨q,wholeV,_⟩
    exact far (fun e he f hf => (wholeV _ he).trans (wholeV _ hf).symm)
  refine ⟨isolated x,isolated y,isolated z,?_⟩
  rintro ⟨ay,az⟩
  obtain ⟨q,qx,qy,qz⟩ := corner_part G (h.support _ _ dis.2.2) ay az
  exact (excluded_varies G h dis.1.symm (p := q) (fun w wu wv => by
    rcases whole wv wu with rfl | rfl | rfl <;> assumption)).2 own

private abbrev CMap := L → L → L → Prop

private def get (f : CMap) (v a b : L) := f v (min a b) (max a b)

private theorem get_corner (v a b : L) : get (corner G) v a b ↔ corner G v a b := by
  by_cases le : a≤b
  · simp [get,min_eq_left le,max_eq_right le]
  · have rev : b≤a := le_of_not_ge le
    simp only [get,min_eq_right rev,max_eq_left rev]
    exact corner_symm G _ _ _

private def rows (R : L → L → L → L → L → Prop) :=
  R 0 1 2 3 4 ∧ R 1 0 2 3 4 ∧ R 2 0 1 3 4 ∧ R 3 0 1 2 4 ∧ R 4 0 1 2 3

private def triples (T : L → L → L → Prop) :=
  T 0 1 2 ∧ T 0 1 3 ∧ T 0 1 4 ∧ T 0 2 3 ∧ T 0 2 4 ∧
  T 0 3 4 ∧ T 1 2 3 ∧ T 1 2 4 ∧ T 1 3 4 ∧ T 2 3 4

private def rowRules (f : CMap) (v a b c d : L) :=
  let R := get f
  coherent (R v a b) (R v a c) (R v b c) ∧ coherent (R v a b) (R v a d) (R v b d) ∧
  coherent (R v a c) (R v a d) (R v c d) ∧ coherent (R v b c) (R v b d) (R v c d) ∧
  ¬(R v a b ∧ R v a c ∧ R v a d) ∧
  guard R v a b c d ∧ guard R v b a c d ∧ guard R v c a b d ∧ guard R v d a b c

private def covered (f : CMap) (a b c : L) := get f a b c ∨ get f b a c ∨ get f c a b
private def singleCorner (f : CMap) (a b c : L) :=
  CircuitReduction.OneCorner (get f a b c) (get f b a c) (get f c a b)

private def paired (f : CMap) (v a b c d : L) :=
  (get f v a b ∧ get f v c d) ∨ (get f v a c ∧ get f v b d) ∨
    (get f v a d ∧ get f v b c)

private theorem rules_from_banks (h : Terminal G) {v a b c d : L} (five : Five v a b c d) :
    rowRules (corner G) v a b c d := by
  have other (x y z w : L) (perm : Five v x y z w) : guard (get (corner G)) v x y z w := by
    simpa only [guard,get_corner] using guard_of G h perm
  have va : v≠a ∧ v≠b ∧ v≠c ∧ v≠d := by simp [Five,List.nodup_cons] at five; tauto
  have hno : ¬(corner G v a b ∧ corner G v a c ∧ corner G v a d) :=
    fun ⟨ha,hb,hc⟩ => no_row_four G h five ha hb hc
  have rearr : Five v b a c d ∧ Five v c a b d ∧ Five v d a b c := by
    simp [Five,List.nodup_cons] at *; grind
  refine ⟨?_,?_,?_,?_,?_,other _ _ _ _ five,other _ _ _ _ rearr.1,
    other _ _ _ _ rearr.2.1,other _ _ _ _ rearr.2.2⟩
  · simpa only [coherent,get_corner] using transitive G h v a b c va.1 va.2.1 va.2.2.1
  · simpa only [coherent,get_corner] using transitive G h v a b d va.1 va.2.1 va.2.2.2
  · simpa only [coherent,get_corner] using transitive G h v a c d va.1 va.2.2.1 va.2.2.2
  · simpa only [coherent,get_corner] using transitive G h v b c d va.2.1 va.2.2.1 va.2.2.2
  · simpa only [get_corner] using hno

private theorem all_rules (h : Terminal G) : rows (rowRules (corner G)) := by
  exact ⟨rules_from_banks G h (v := 0) (a := 1) (b := 2) (c := 3) (d := 4) (by decide),
    rules_from_banks G h (v := 1) (a := 0) (b := 2) (c := 3) (d := 4) (by decide),
    rules_from_banks G h (v := 2) (a := 0) (b := 1) (c := 3) (d := 4) (by decide),
    rules_from_banks G h (v := 3) (a := 0) (b := 1) (c := 2) (d := 4) (by decide),
    rules_from_banks G h (v := 4) (a := 0) (b := 1) (c := 2) (d := 3) (by decide)⟩

private theorem all_covered (h : Terminal G) : triples (covered (corner G)) := by
  have one (a b c : L) (ab : a≠b) (bc : b≠c) (ca : c≠a) : covered (corner G) a b c := by
    simpa only [covered,get_corner] using one_blocked G h ab bc ca
  exact ⟨one 0 1 2 (by decide) (by decide) (by decide),
    one 0 1 3 (by decide) (by decide) (by decide),
    one 0 1 4 (by decide) (by decide) (by decide),
    one 0 2 3 (by decide) (by decide) (by decide),
    one 0 2 4 (by decide) (by decide) (by decide),
    one 0 3 4 (by decide) (by decide) (by decide),
    one 1 2 3 (by decide) (by decide) (by decide),
    one 1 2 4 (by decide) (by decide) (by decide),
    one 1 3 4 (by decide) (by decide) (by decide),
    one 2 3 4 (by decide) (by decide) (by decide)⟩


private theorem bit_row : ∀ a b c d e f : Bool,
    coherent (a=true) (b=true) (d=true) → coherent (a=true) (c=true) (e=true) →
    coherent (b=true) (c=true) (f=true) → coherent (d=true) (e=true) (f=true) →
    ¬(a=true ∧ b=true ∧ c=true) →
    ∃ r : FiveCornerTable.Row, FiveCornerTable.bit r 0 = a ∧
      FiveCornerTable.bit r 1 = b ∧
      FiveCornerTable.bit r 2 = c ∧
      FiveCornerTable.bit r 3 = d ∧
      FiveCornerTable.bit r 4 = e ∧
      FiveCornerTable.bit r 5 = f := by
  intro a b c d e f h1 h2 h3 h4 none
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [coherent] at * <;> first
    | exact ⟨0, by decide⟩
    | exact ⟨1, by decide⟩
    | exact ⟨2, by decide⟩
    | exact ⟨3, by decide⟩
    | exact ⟨4, by decide⟩
    | exact ⟨5, by decide⟩
    | exact ⟨6, by decide⟩
    | exact ⟨7, by decide⟩
    | exact ⟨8, by decide⟩
    | exact ⟨9, by decide⟩
    | exact ⟨10, by decide⟩
    | exact ⟨11, by decide⟩
    | exact ⟨12, by decide⟩
    | exact ⟨13, by decide⟩

private theorem encode_row (f : CMap) (v a b c d : L) (r : rowRules f v a b c d) :
    ∃ q : FiveCornerTable.Row,
      FiveCornerTable.bit q 0 = decide (get f v a b) ∧
      FiveCornerTable.bit q 1 = decide (get f v a c) ∧
      FiveCornerTable.bit q 2 = decide (get f v a d) ∧
      FiveCornerTable.bit q 3 = decide (get f v b c) ∧
      FiveCornerTable.bit q 4 = decide (get f v b d) ∧
      FiveCornerTable.bit q 5 = decide (get f v c d) := by
  obtain ⟨t0,t1,t2,t3,none,_⟩ := r
  apply bit_row <;> simp only [coherent,decide_eq_true_eq] at * <;> assumption

private theorem get_increasing (f : CMap) (v a b : L) (h : a < b) : get f v a b = f v a b :=
  by simp [get,min_eq_left h.le,max_eq_right h.le]

private theorem get_decreasing (f : CMap) (v a b : L) (h : b < a) : get f v a b = f v b a :=
  by simp [get,min_eq_right h.le,max_eq_left h.le]

private theorem guard_disjunction {x y a b c d e : Prop}
    (h : x → y → ¬a ∧ ¬b ∧ ¬c ∧ ¬(d ∧ e)) :
    ¬x ∨ ¬y ∨ ¬a ∧ ¬b ∧ ¬c ∧ (¬d ∨ ¬e) := by tauto

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 9000 in
set_option maxHeartbeats 650000 in
private theorem profile_table (f : CMap) (hrows : rows (rowRules f)) (htri : triples (covered f)) :
    rows (paired f) ∧ triples (singleCorner f) := by
  obtain ⟨R0,R1,R2,R3,R4⟩ := hrows
  obtain ⟨C012,C013,C014,C023,C024,C034,C123,C124,C134,C234⟩ := htri
  obtain ⟨r0,b00,b01,b02,b03,b04,b05⟩ := encode_row f 0 1 2 3 4 R0
  obtain ⟨_,_,_,_,_,g01,g02,g03,g04⟩ := R0
  obtain ⟨r1,b10,b11,b12,b13,b14,b15⟩ := encode_row f 1 0 2 3 4 R1
  obtain ⟨_,_,_,_,_,g10,g12,g13,g14⟩ := R1
  obtain ⟨r2,b20,b21,b22,b23,b24,b25⟩ := encode_row f 2 0 1 3 4 R2
  obtain ⟨_,_,_,_,_,g20,g21,g23,g24⟩ := R2
  obtain ⟨r3,b30,b31,b32,b33,b34,b35⟩ := encode_row f 3 0 1 2 4 R3
  obtain ⟨_,_,_,_,_,g30,g31,g32,g34⟩ := R3
  obtain ⟨r4,b40,b41,b42,b43,b44,b45⟩ := encode_row f 4 0 1 2 3 R4
  obtain ⟨_,_,_,_,_,g40,g41,g42,g43⟩ := R4
  simp only [guard,covered] at g01 g02 g03 g04 g10 g12 g13 g14 g20 g21 g23 g24 g30 g31 g32 g34 g40 g41 g42 g43 C012 C013 C014 C023 C024 C034 C123 C124 C134 C234
  simp only [get_increasing f _ 0 1 (by decide),
    get_decreasing f _ 1 0 (by decide),
    get_increasing f _ 0 2 (by decide),
    get_decreasing f _ 2 0 (by decide),
    get_increasing f _ 0 3 (by decide),
    get_decreasing f _ 3 0 (by decide),
    get_increasing f _ 0 4 (by decide),
    get_decreasing f _ 4 0 (by decide),
    get_increasing f _ 1 2 (by decide),
    get_decreasing f _ 2 1 (by decide),
    get_increasing f _ 1 3 (by decide),
    get_decreasing f _ 3 1 (by decide),
    get_increasing f _ 1 4 (by decide),
    get_decreasing f _ 4 1 (by decide),
    get_increasing f _ 2 3 (by decide),
    get_decreasing f _ 3 2 (by decide),
    get_increasing f _ 2 4 (by decide),
    get_decreasing f _ 4 2 (by decide),
    get_increasing f _ 3 4 (by decide),
    get_decreasing f _ 4 3 (by decide)] at g01 g02 g03 g04 g10 g12 g13 g14 g20 g21 g23 g24 g30 g31 g32 g34 g40 g41 g42 g43 C012 C013 C014 C023 C024 C034 C123 C124 C134 C234 b00 b01 b02 b03 b04 b05 b10 b11 b12 b13 b14 b15 b20 b21 b22 b23 b24 b25 b30 b31 b32 b33 b34 b35 b40 b41 b42 b43 b44 b45 ⊢
  have gate1 : FiveCornerTable.gate1 r0 r1 = true := by
    simp only [FiveCornerTable.gate1,b00,b01,b02,b03,b04,b05,b10,b11,b12,b13,b14,b15,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_true_eq,decide_eq_false_iff_not,and_assoc,or_assoc]
    exact ⟨guard_disjunction g10,guard_disjunction g01⟩
  have gate2 : FiveCornerTable.gate2 r0 r1 r2 = true := by
    simp only [FiveCornerTable.gate2,b00,b01,b02,b03,b04,b05,b10,b11,b12,b13,b14,b15,b20,b21,b22,b23,b24,b25,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_true_eq,decide_eq_false_iff_not,and_assoc,or_assoc]
    exact ⟨guard_disjunction g20,guard_disjunction g02,guard_disjunction g21,guard_disjunction g12,C012⟩
  have gate3 : FiveCornerTable.gate3 r0 r1 r2 r3 = true := by
    simp only [FiveCornerTable.gate3,b00,b01,b02,b03,b04,b05,b10,b11,b12,b13,b14,b15,b20,b21,b22,b23,b24,b25,b30,b31,b32,b33,b34,b35,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_true_eq,decide_eq_false_iff_not,and_assoc,or_assoc]
    exact ⟨guard_disjunction g30,guard_disjunction g03,guard_disjunction g31,guard_disjunction g13,guard_disjunction g32,guard_disjunction g23,C013,C023,C123⟩
  have gate4 : FiveCornerTable.gate4 r0 r1 r2 r3 r4 = true := by
    simp only [FiveCornerTable.gate4,b00,b01,b02,b03,b04,b05,b10,b11,b12,b13,b14,b15,b20,b21,b22,b23,b24,b25,b30,b31,b32,b33,b34,b35,b40,b41,b42,b43,b44,b45,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_true_eq,decide_eq_false_iff_not,and_assoc,or_assoc]
    exact ⟨guard_disjunction g40,guard_disjunction g04,guard_disjunction g41,guard_disjunction g14,guard_disjunction g42,guard_disjunction g24,guard_disjunction g43,guard_disjunction g34,C014,C024,C034,C124,C134,C234⟩
  have final := FiveCornerTable.classified r0 r1 r2 r3 r4 gate1 gate2 gate3 gate4
  simp only [FiveCornerTable.complete,FiveCornerTable.unique,b00,b01,b02,b03,b04,b05,b10,b11,b12,b13,b14,b15,b20,b21,b22,b23,b24,b25,b30,b31,b32,b33,b34,b35,b40,b41,b42,b43,b44,b45,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_true_eq,decide_eq_false_iff_not] at final
  simp only [rows,triples,paired,singleCorner,CircuitReduction.OneCorner,
    get_increasing f _ 0 1 (by decide),
    get_decreasing f _ 1 0 (by decide),
    get_increasing f _ 0 2 (by decide),
    get_decreasing f _ 2 0 (by decide),
    get_increasing f _ 0 3 (by decide),
    get_decreasing f _ 3 0 (by decide),
    get_increasing f _ 0 4 (by decide),
    get_decreasing f _ 4 0 (by decide),
    get_increasing f _ 1 2 (by decide),
    get_decreasing f _ 2 1 (by decide),
    get_increasing f _ 1 3 (by decide),
    get_decreasing f _ 3 1 (by decide),
    get_increasing f _ 1 4 (by decide),
    get_decreasing f _ 4 1 (by decide),
    get_increasing f _ 2 3 (by decide),
    get_decreasing f _ 3 2 (by decide),
    get_increasing f _ 2 4 (by decide),
    get_decreasing f _ 4 2 (by decide),
    get_increasing f _ 3 4 (by decide),
    get_decreasing f _ 4 3 (by decide)]
  simp only [and_assoc,or_assoc] at final ⊢
  exact final


/-- The four nonempty parallel classes incident to each label separate into
two pairs, with the two banks of each pair wholly contained in one part.
The two parts are distinct by the local degree bound. -/
theorem paired_banks (h : Terminal G) (v : L) :
    ∃ (a b c d : L) (p q : P), Five v a b c d ∧ p≠q ∧
      inPart G v a p ∧ inPart G v b p ∧ inPart G v c q ∧ inPart G v d q := by
  have all := (profile_table _ (all_rules G h) (all_covered G h)).1
  obtain ⟨h0,h1,h2,h3,h4⟩ := all
  have pair (a b c d : L) (five : Five v a b c d) (ab : corner G v a b) (cd : corner G v c d) :
      ∃ (a b c d : L) (p q : P), Five v a b c d ∧ p≠q ∧
        inPart G v a p ∧ inPart G v b p ∧ inPart G v c q ∧ inPart G v d q := by
    obtain ⟨p,pa,pb⟩ := ab
    obtain ⟨q,qc,qd⟩ := cd
    refine ⟨a,b,c,d,p,q,five,?_,pa,pb,qc,qd⟩
    rintro rfl
    apply only_three G h v p
    intro x ne
    rcases exhaustive _ _ _ _ _ five x with rfl | rfl | rfl | rfl | rfl
    · exact (ne rfl).elim
    · exact pa
    · exact pb
    · exact qc
    · exact qd
  have run (a b c d : L) (five : Five v a b c d) (pick : paired (corner G) v a b c d) :
      ∃ (a b c d : L) (p q : P), Five v a b c d ∧ p≠q ∧
        inPart G v a p ∧ inPart G v b p ∧ inPart G v c q ∧ inPart G v d q := by
    simp only [paired,get_corner] at pick
    rcases pick with ⟨hab,hcd⟩ | ⟨hac,hbd⟩ | ⟨had,hbc⟩
    · exact pair _ _ _ _ five hab hcd
    · exact pair a c b d (by simp [Five,List.nodup_cons] at *; grind) hac hbd
    · exact pair a d b c (by simp [Five,List.nodup_cons] at *; grind) had hbc
  fin_cases v
  · exact run 1 2 3 4 (by decide) h0
  · exact run 0 2 3 4 (by decide) h1
  · exact run 0 1 3 4 (by decide) h2
  · exact run 0 1 2 4 (by decide) h3
  · exact run 0 1 2 3 (by decide) h4

/-- No parallel class varies between forbidden parts at either end. -/
theorem all_uniform (h : Terminal G) (v u : L) (vu : v≠u) : uniform G v u := by
  obtain ⟨a,b,c,d,p,q,five,_,ha,hb,hc,hd⟩ := paired_banks G h v
  have single {w : L} {r : P} (hit : inPart G v w r) : uniform G v w :=
    fun e he f hf => (hit _ he).trans (hit _ hf).symm
  rcases exhaustive _ _ _ _ _ five u with rfl | rfl | rfl | rfl | rfl
  · exact (vu rfl).elim
  · exact single ha
  · exact single hb
  · exact single hc
  · exact single hd

private theorem rotate {p q r : Prop} : CircuitReduction.OneCorner p q r → CircuitReduction.OneCorner q r p := by
  unfold CircuitReduction.OneCorner; tauto

private theorem reverse {p q r : Prop} : CircuitReduction.OneCorner p q r → CircuitReduction.OneCorner p r q := by
  unfold CircuitReduction.OneCorner; tauto

/-- Exactly one corner is blocked on every triangle of labels. -/
theorem unique_corner (h : Terminal G) (a b c : L) (ab : a≠b) (bc : b≠c) (ca : c≠a) :
    CircuitReduction.OneCorner (corner G a b c) (corner G b a c) (corner G c a b) := by
  have all := (profile_table _ (all_rules G h) (all_covered G h)).2
  have goal (i j m : L) (x : i<j) (y : j<m) : singleCorner (corner G) i j m := by
    have cases : ∀ i j m : L, i<j → j<m →
        (i=0 ∧ j=1 ∧ m=2) ∨ (i=0 ∧ j=1 ∧ m=3) ∨ (i=0 ∧ j=1 ∧ m=4) ∨ (i=0 ∧ j=2 ∧ m=3) ∨
        (i=0 ∧ j=2 ∧ m=4) ∨ (i=0 ∧ j=3 ∧ m=4) ∨ (i=1 ∧ j=2 ∧ m=3) ∨
        (i=1 ∧ j=2 ∧ m=4) ∨ (i=1 ∧ j=3 ∧ m=4) ∨ (i=2 ∧ j=3 ∧ m=4) := by decide
    obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9⟩ := all
    rcases cases i j m x y with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> assumption
  have sorted (i j m : L) (x : i<j) (y : j<m) :
      CircuitReduction.OneCorner (corner G i j m) (corner G j i m) (corner G m i j) := by
    simpa only [singleCorner,get_corner] using goal i j m x y
  rcases lt_or_gt_of_ne ab with p | p <;> rcases lt_or_gt_of_ne bc with q | q
  · exact sorted _ _ _ p q
  · rcases lt_or_gt_of_ne ca with r | r
    · simpa only [corner_symm G a c b,corner_symm G b c a] using rotate (sorted _ _ _ r p)
    · simpa only [corner_symm G a c b] using reverse (sorted _ _ _ r q)
  · rcases lt_or_gt_of_ne ca with r | r
    · simpa only [corner_symm G b c a,corner_symm G c b a] using rotate (rotate (sorted _ _ _ q r))
    · simpa only [corner_symm G c b a] using reverse (rotate (sorted _ _ _ p r))
  · simpa only [corner_symm G a c b,corner_symm G b c a,corner_symm G c b a] using
      reverse (rotate (rotate (sorted _ _ _ q p)))

end Overfull.FiveCorners
