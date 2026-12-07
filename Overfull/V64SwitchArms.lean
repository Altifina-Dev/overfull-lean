import Overfull.V64SwitchKempeSets

/-! The alternating paths of the parity correction in the proof of
Theorem 4.1 (TeX lines 2126–2151). "The `(c_t,c_{t+2})`-alternating path
starts at `x_t`, passes through `u`, and then reaches `z_t`. It stops there if
`z_t ∉ U`, because the helper color is missing. Otherwise it takes one more
edge and stops at a private end."

An arm is such a path, given by its set of vertices. The file contains the two
shapes of an arm, the simultaneous switch on two arms with the same labels at
their ends, and the switch on the final two-edge path. -/

set_option autoImplicit false

namespace Overfull.V64.Kempe

open Finset
open scoped Classical

variable {W F C : Type*} {H : Multigraph W F}

/-- An alternating path for the colors `a` and `b` through the vertex `hub`,
with vertex set `S` and with the ends `start` and `finish`: the set is a union
of alternating components, every such union that meets it contains the hub,
and exactly one of the two colors is present precisely at the two ends. -/
structure Arm (f : Coloring H C) (a b : C) (hub start finish : W) (S : Finset W) : Prop where
  closed : Closed f a b S
  connected : ∀ T, Closed f a b T → ∀ x ∈ S, x ∈ T → hub ∈ T
  centre : hub ∈ S
  ends : ∀ v, v ∈ S ∧ ¬ (hit f v a ↔ hit f v b) ↔ v = start ∨ v = finish
  distinct : start ≠ finish

/-- A switch on two other colors does not change an arm. -/
theorem Arm.transport {f g : Coloring H C} {a b : C} {hub start finish : W} {S : Finset W}
    (A : Arm f a b hub start finish S) (sameA : ∀ e, g e = a ↔ f e = a)
    (sameB : ∀ e, g e = b ↔ f e = b) : Arm g a b hub start finish S := by
  have act (e : F) : active g a b e ↔ active f a b e := or_congr (sameA e) (sameB e)
  have cl (T : Finset W) : Closed g a b T ↔ Closed f a b T :=
    ⟨fun h e he => h e ((act e).mpr he),fun h e he => h e ((act e).mp he)⟩
  have hits (v : W) (c : C) (same : ∀ e, g e = c ↔ f e = c) : hit g v c ↔ hit f v c :=
    ⟨fun ⟨e,he,col⟩ => ⟨e,he,(same e).mp col⟩,fun ⟨e,he,col⟩ => ⟨e,he,(same e).mpr col⟩⟩
  refine ⟨(cl S).mpr A.closed,fun T hT => A.connected T ((cl T).mp hT),A.centre,?_,A.distinct⟩
  intro v
  rw [hits v a sameA,hits v b sameB]
  exact A.ends v

section Shapes

variable [Fintype F]

/-- The short path `x — u — z`: the copy of the helper color `b` at `u` ends
in the vertex `x` of degree one, and the helper color is missing at the other
end `z` of the copy of the color `a` at `u`. -/
theorem short_arm (f : Coloring H C) {a b : C} (ab : a ≠ b) {x u z : W} {eb ea : F}
    (leaf : H.degree x = 1) (xb : H.Incident x eb) (ub : H.Incident u eb) (colb : f eb = b)
    (ua : H.Incident u ea) (za : H.Incident z ea) (cola : f ea = a) (uz : u ≠ z)
    (absent : ¬ hit f z b) : Arm f a b u x z {x,u,z} := by
  have edges : eb ≠ ea := by
    intro eq
    rw [eq] at colb
    exact ab (cola.symm.trans colb)
  have xu : x ≠ u := by
    intro eq
    rw [← eq] at ua
    exact edges (H.eq_of_degree_one leaf xb ua)
  have xz : x ≠ z := by
    intro eq
    rw [← eq] at za
    exact edges (H.eq_of_degree_one leaf xb za)
  have atX (c : C) : hit f x c ↔ c = b := by
    constructor
    · rintro ⟨e,he,col⟩
      rw [H.eq_of_degree_one leaf he xb] at col
      exact col.symm.trans colb
    · intro h
      exact ⟨eb,xb,colb.trans h.symm⟩
  have memX : x ∈ ({x,u,z} : Finset W) := by simp
  have memU : u ∈ ({x,u,z} : Finset W) := by simp
  have memZ : z ∈ ({x,u,z} : Finset W) := by simp
  have cases (w : W) (hw : w ∈ ({x,u,z} : Finset W)) : w = x ∨ w = u ∨ w = z := by
    simpa using hw
  refine ⟨closed_of_local ?_,?_,memU,?_,xz⟩
  · intro w hw e he act y hy
    rcases cases w hw with h | h | h
    · rw [h] at he
      rw [H.eq_of_degree_one leaf he xb] at hy
      exact mem_of_ends xb ub xu memX memU hy
    · rw [h] at he
      rcases act with col | col
      · rw [f.proper he ua (col.trans cola.symm)] at hy
        exact mem_of_ends ua za uz memU memZ hy
      · rw [f.proper he ub (col.trans colb.symm)] at hy
        exact mem_of_ends xb ub xu memX memU hy
    · rw [h] at he
      rcases act with col | col
      · rw [f.proper he za (col.trans cola.symm)] at hy
        exact mem_of_ends ua za uz memU memZ hy
      · exact (absent ⟨e,he,col⟩).elim
  · intro T closed w hw wt
    rcases cases w hw with h | h | h
    · rw [h] at wt
      exact (closed.incident_iff (Or.inr colb) xb ub).mp wt
    · rw [h] at wt
      exact wt
    · rw [h] at wt
      exact (closed.incident_iff (Or.inl cola) ua za).mpr wt
  · intro v
    constructor
    · rintro ⟨hv,odd⟩
      rcases cases v hv with h | h | h
      · exact Or.inl h
      · exfalso
        apply odd
        rw [h]
        exact ⟨fun _ => ⟨eb,ub,colb⟩,fun _ => ⟨ea,ua,cola⟩⟩
      · exact Or.inr h
    · rintro (h | h)
      · rw [h]
        exact ⟨memX,fun iff => ab ((atX a).mp (iff.mpr ((atX b).mpr rfl)))⟩
      · rw [h]
        exact ⟨memZ,fun iff => absent (iff.mp ⟨ea,za,cola⟩)⟩

/-- The long path `x — u — z — y`: the copy of the color `a` at `u` ends in
`z`, and the copies of the helper color `b` at `u` and at `z` end in the
vertices `x` and `y` of degree one. -/
theorem long_arm (f : Coloring H C) {a b : C} (ab : a ≠ b) {x u z y : W} {eb ea eb' : F}
    (leafx : H.degree x = 1) (xb : H.Incident x eb) (ub : H.Incident u eb) (colb : f eb = b)
    (ua : H.Incident u ea) (za : H.Incident z ea) (cola : f ea = a) (uz : u ≠ z)
    (zb : H.Incident z eb') (yb : H.Incident y eb') (colb' : f eb' = b)
    (leafy : H.degree y = 1) : Arm f a b u x y {x,u,z,y} := by
  have edges : eb ≠ ea := by
    intro eq
    rw [eq] at colb
    exact ab (cola.symm.trans colb)
  have edges' : eb' ≠ ea := by
    intro eq
    rw [eq] at colb'
    exact ab (cola.symm.trans colb')
  have xu : x ≠ u := by
    intro eq
    rw [← eq] at ua
    exact edges (H.eq_of_degree_one leafx xb ua)
  have xz : x ≠ z := by
    intro eq
    rw [← eq] at za
    exact edges (H.eq_of_degree_one leafx xb za)
  have zy : z ≠ y := by
    intro eq
    rw [eq] at za
    exact edges' (H.eq_of_degree_one leafy yb za)
  have xy : x ≠ y := by
    intro eq
    rw [← eq] at yb
    have same := H.eq_of_degree_one leafx xb yb
    rw [← same] at zb
    rcases H.eq_or_eq_otherEnd xb zb with h | h
    · exact xz h.symm
    · rw [H.otherEnd_eq xb ub xu.symm] at h
      exact uz h.symm
  have atX (c : C) : hit f x c ↔ c = b := by
    constructor
    · rintro ⟨e,he,col⟩
      rw [H.eq_of_degree_one leafx he xb] at col
      exact col.symm.trans colb
    · intro h
      exact ⟨eb,xb,colb.trans h.symm⟩
  have atY (c : C) : hit f y c ↔ c = b := by
    constructor
    · rintro ⟨e,he,col⟩
      rw [H.eq_of_degree_one leafy he yb] at col
      exact col.symm.trans colb'
    · intro h
      exact ⟨eb',yb,colb'.trans h.symm⟩
  have memX : x ∈ ({x,u,z,y} : Finset W) := by simp
  have memU : u ∈ ({x,u,z,y} : Finset W) := by simp
  have memZ : z ∈ ({x,u,z,y} : Finset W) := by simp
  have memY : y ∈ ({x,u,z,y} : Finset W) := by simp
  have cases (w : W) (hw : w ∈ ({x,u,z,y} : Finset W)) : w = x ∨ w = u ∨ w = z ∨ w = y := by
    simpa using hw
  refine ⟨closed_of_local ?_,?_,memU,?_,xy⟩
  · intro w hw e he act v hv
    rcases cases w hw with h | h | h | h
    · rw [h] at he
      rw [H.eq_of_degree_one leafx he xb] at hv
      exact mem_of_ends xb ub xu memX memU hv
    · rw [h] at he
      rcases act with col | col
      · rw [f.proper he ua (col.trans cola.symm)] at hv
        exact mem_of_ends ua za uz memU memZ hv
      · rw [f.proper he ub (col.trans colb.symm)] at hv
        exact mem_of_ends xb ub xu memX memU hv
    · rw [h] at he
      rcases act with col | col
      · rw [f.proper he za (col.trans cola.symm)] at hv
        exact mem_of_ends ua za uz memU memZ hv
      · rw [f.proper he zb (col.trans colb'.symm)] at hv
        exact mem_of_ends zb yb zy memZ memY hv
    · rw [h] at he
      rw [H.eq_of_degree_one leafy he yb] at hv
      exact mem_of_ends zb yb zy memZ memY hv
  · intro T closed w hw wt
    rcases cases w hw with h | h | h | h
    · rw [h] at wt
      exact (closed.incident_iff (Or.inr colb) xb ub).mp wt
    · rw [h] at wt
      exact wt
    · rw [h] at wt
      exact (closed.incident_iff (Or.inl cola) ua za).mpr wt
    · rw [h] at wt
      exact (closed.incident_iff (Or.inl cola) ua za).mpr
        ((closed.incident_iff (Or.inr colb') zb yb).mpr wt)
  · intro v
    constructor
    · rintro ⟨hv,odd⟩
      rcases cases v hv with h | h | h | h
      · exact Or.inl h
      · exfalso
        apply odd
        rw [h]
        exact ⟨fun _ => ⟨eb,ub,colb⟩,fun _ => ⟨ea,ua,cola⟩⟩
      · exfalso
        apply odd
        rw [h]
        exact ⟨fun _ => ⟨eb',zb,colb'⟩,fun _ => ⟨ea,za,cola⟩⟩
      · exact Or.inr h
    · rintro (h | h)
      · rw [h]
        exact ⟨memX,fun iff => ab ((atX a).mp (iff.mpr ((atX b).mpr rfl)))⟩
      · rw [h]
        exact ⟨memY,fun iff => ab ((atY a).mp (iff.mpr ((atY b).mpr rfl)))⟩

end Shapes

section Switches

variable [Fintype W]

/-- "For each pair `c_t,c_{t+2}`, interchange the colors on the paths at
these two chosen vertices. They are distinct alternating components for that
pair, since the second vertex is outside the first path. Hence the switches
preserve properness. The two paths have the same starting label and the same
far-end label. Their combined switch therefore changes each color's coverage
an even number of times at every label and preserves all coverage parities"
(TeX lines 2137–2144). The copy of the second color at the first hub receives
the first color, and the copies of every third color stay. -/
theorem switch_two_arms (f : Coloring H C) {a b : C} {u v x y z t : W} {S T : Finset W}
    (A : Arm f a b u x y S) (B : Arm f a b v z t T) (free : v ∉ S) {L : Type*} (lab : W → L)
    (starts : lab x = lab z) (finishes : lab y = lab t) :
    ∃ g : Coloring H C,
      (∀ c l, H.coverCount g c (fun w => lab w = l) % 2 =
        H.coverCount f c (fun w => lab w = l) % 2) ∧
      (∀ e, H.Incident u e → f e = b → g e = a) ∧
      ∀ c, c ≠ a → c ≠ b → ∀ e, g e = c ↔ f e = c := by
  have dis : Disjoint S T :=
    disjoint_left.mpr fun w ws wt => free (B.connected S A.closed w wt ws)
  obtain ⟨g,value⟩ := switch_closed f a b (S ∪ T) (A.closed.union B.closed)
  refine ⟨g,?_,?_,fun c ca cb e => switched_other value ca cb e⟩
  · intro c l
    rw [switch_coverCount value (fun w => lab w = l) c]
    by_cases pair : c = a ∨ c = b
    · rw [ite_eq_left pair]
      have even : (univ.filter fun w => lab w = l ∧ w ∈ S ∪ T ∧
          ¬ (hit f w a ↔ hit f w b)).card % 2 = 0 := by
        have eq : (univ.filter fun w => lab w = l ∧ w ∈ S ∪ T ∧ ¬ (hit f w a ↔ hit f w b)) =
            ({x,y} : Finset W).filter (fun w => lab w = l) ∪
              ({z,t} : Finset W).filter (fun w => lab w = l) := by
          ext w
          simp only [mem_filter,mem_univ,true_and,mem_union,mem_insert,mem_singleton]
          constructor
          · rintro ⟨hl,hw | hw,odd⟩
            · exact Or.inl ⟨(A.ends w).mp ⟨hw,odd⟩,hl⟩
            · exact Or.inr ⟨(B.ends w).mp ⟨hw,odd⟩,hl⟩
          · rintro (⟨hw,hl⟩ | ⟨hw,hl⟩)
            · obtain ⟨ws,odd⟩ := (A.ends w).mpr hw
              exact ⟨hl,Or.inl ws,odd⟩
            · obtain ⟨wt,odd⟩ := (B.ends w).mpr hw
              exact ⟨hl,Or.inr wt,odd⟩
        have apart : Disjoint (({x,y} : Finset W).filter (fun w => lab w = l))
            (({z,t} : Finset W).filter (fun w => lab w = l)) := by
          apply disjoint_left.mpr
          intro w hw hw'
          have ws : w ∈ S := ((A.ends w).mpr (by simpa using (mem_filter.mp hw).1)).1
          have wt : w ∈ T := ((B.ends w).mpr (by simpa using (mem_filter.mp hw').1)).1
          exact disjoint_left.mp dis ws wt
        rw [eq,card_union_of_disjoint apart,pair_count _ A.distinct,pair_count _ B.distinct,
          starts,finishes]
        omega
      omega
    · rw [ite_eq_right pair,Nat.add_zero]
  · intro e he hb
    rw [value e u he,ite_eq_left (mem_union_left _ A.centre),hb,Equiv.swap_apply_right]

/-- "At the first chosen vertex, the edges formerly colored `c_3,c_4` now have
colors `c_1,c_2`. Their private ends lie at `i,j`. They form an isolated
two-edge `(c_1,c_2)`-alternating path. Interchanging its colors changes which
of these two colors covers each end, and therefore toggles exactly the four
required parities" (TeX lines 2147–2151). -/
theorem leaf_switch [Fintype F] (g : Coloring H C) {a b : C} (ab : a ≠ b) {u x y : W}
    {ex ey : F} (leafx : H.degree x = 1) (leafy : H.degree y = 1) (xe : H.Incident x ex)
    (uex : H.Incident u ex) (ye : H.Incident y ey) (uey : H.Incident u ey) (colx : g ex = a)
    (coly : g ey = b) {L : Type*} (lab : W → L) :
    ∃ g' : Coloring H C, ∀ c l, H.coverCount g' c (fun w => lab w = l) % 2 =
      (H.coverCount g c (fun w => lab w = l) +
        if c = a ∨ c = b then (if lab x = l then 1 else 0) + (if lab y = l then 1 else 0)
          else 0) % 2 := by
  have edges : ex ≠ ey := by
    intro eq
    rw [eq] at colx
    exact ab (colx.symm.trans coly)
  have xu : x ≠ u := by
    intro eq
    rw [← eq] at uey
    exact edges (H.eq_of_degree_one leafx xe uey)
  have yu : y ≠ u := by
    intro eq
    rw [← eq] at uex
    exact edges (H.eq_of_degree_one leafy uex ye)
  have xy : x ≠ y := by
    intro eq
    rw [← eq] at ye
    exact edges (H.eq_of_degree_one leafx xe ye)
  have atX (c : C) : hit g x c ↔ c = a := by
    constructor
    · rintro ⟨e,he,col⟩
      rw [H.eq_of_degree_one leafx he xe] at col
      exact col.symm.trans colx
    · intro h
      exact ⟨ex,xe,colx.trans h.symm⟩
  have atY (c : C) : hit g y c ↔ c = b := by
    constructor
    · rintro ⟨e,he,col⟩
      rw [H.eq_of_degree_one leafy he ye] at col
      exact col.symm.trans coly
    · intro h
      exact ⟨ey,ye,coly.trans h.symm⟩
  have memX : x ∈ ({x,u,y} : Finset W) := by simp
  have memU : u ∈ ({x,u,y} : Finset W) := by simp
  have memY : y ∈ ({x,u,y} : Finset W) := by simp
  have closed : Closed g a b {x,u,y} := by
    apply closed_of_local
    intro w hw e he act v hv
    have cases : w = x ∨ w = u ∨ w = y := by simpa using hw
    rcases cases with h | h | h
    · rw [h] at he
      rw [H.eq_of_degree_one leafx he xe] at hv
      exact mem_of_ends xe uex xu memX memU hv
    · rw [h] at he
      rcases act with col | col
      · rw [g.proper he uex (col.trans colx.symm)] at hv
        exact mem_of_ends xe uex xu memX memU hv
      · rw [g.proper he uey (col.trans coly.symm)] at hv
        exact mem_of_ends ye uey yu memY memU hv
    · rw [h] at he
      rw [H.eq_of_degree_one leafy he ye] at hv
      exact mem_of_ends ye uey yu memY memU hv
  obtain ⟨g',value⟩ := switch_closed g a b {x,u,y} closed
  refine ⟨g',fun c l => ?_⟩
  rw [switch_coverCount value (fun w => lab w = l) c]
  by_cases pair : c = a ∨ c = b
  · rw [ite_eq_left pair,ite_eq_left pair]
    have eq : (univ.filter fun w => lab w = l ∧ w ∈ ({x,u,y} : Finset W) ∧
        ¬ (hit g w a ↔ hit g w b)) = ({x,y} : Finset W).filter (fun w => lab w = l) := by
      ext w
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hl,hw | hw | hw,odd⟩
        · exact ⟨Or.inl hw,hl⟩
        · exfalso
          apply odd
          rw [hw]
          exact ⟨fun _ => ⟨ey,uey,coly⟩,fun _ => ⟨ex,uex,colx⟩⟩
        · exact ⟨Or.inr hw,hl⟩
      · rintro ⟨hw | hw,hl⟩
        · refine ⟨hl,Or.inl hw,?_⟩
          rw [hw]
          intro iff
          exact ab ((atX b).mp (iff.mp ((atX a).mpr rfl))).symm
        · refine ⟨hl,Or.inr (Or.inr hw),?_⟩
          rw [hw]
          intro iff
          exact ab ((atY a).mp (iff.mpr ((atY b).mpr rfl)))
    rw [eq,pair_count _ xy]
  · rw [ite_eq_right pair,ite_eq_right pair]

end Switches

end Overfull.V64.Kempe
