import Overfull.BoundaryAlternating

/-! The two possible shapes of one helper-colour arm in §4.2, Step 1. -/

namespace Overfull.BoundaryParity

open Finset SimpleGraph KempeSelection
open scoped Classical

variable {V : Type*} [DecidableEq V] {J : SimpleGraph V} {d : ℕ}

def Closed (f : J.lineGraph.Coloring (Fin d)) (a b : Fin d) (S : Finset V) :=
  ∀ (e : J.edgeSet), active f a b e → ∀ x∈e.val, ∀ y∈e.val, x∈S ↔ y∈S

/-- A helper path with an exceptional centre and both physical endpoints,
together with the incidence properties needed for composing two such paths. -/
structure Arm (f : J.lineGraph.Coloring (Fin d)) (a b : Fin d) (U : Finset V)
    (hub start finish : V) where
  vertices : Finset V
  closed : Closed f a b vertices
  connected : ∀ T, Closed f a b T → ∀ x∈vertices, x∈T → hub∈T
  centre : hub∈vertices
  ends : ∀ v, v∈vertices ∧ ¬(hit f v a ↔ hit f v b) ↔ v=start ∨ v=finish
  distinct : start≠finish
  exceptional : (vertices∩U).card ≤ 2

private theorem edge_unique (f : J.lineGraph.Coloring (Fin d)) {e e' : J.edgeSet} {x : V}
    (m : x∈e.val) (m' : x∈e'.val) (eq : f e=f e') : e=e' := by
  by_contra ne
  exact f.valid (lineGraph_adj_iff_exists.mpr ⟨ne,x,m,m'⟩) eq

omit [DecidableEq V] in
private theorem at_leaf {u v : V} (privateEnd : ∀ w, J.Adj v w ↔ w=u)
    (e : J.edgeSet) (ve : v∈e.val) : e.val=s(v,u) := by
  obtain ⟨e,he⟩ := e
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain rfl|rfl := Sym2.mem_iff.mp ve
    · obtain rfl := (privateEnd y).mp he
      rfl
    · obtain rfl := (privateEnd x).mp (show J.Adj x v from he).symm
      exact Sym2.eq_swap

omit [DecidableEq V] in
private theorem confined (f : J.lineGraph.Coloring (Fin d)) (a b : Fin d) (S : Finset V)
    (localEdge : ∀ x∈S, ∀ (e : J.edgeSet), x∈e.val → active f a b e → ∀ y∈e.val, y∈S) :
    Closed f a b S := fun e act x xe y ye =>
      ⟨fun hx => localEdge x hx e xe act y ye,fun hy => localEdge y hy e ye act x xe⟩

omit [DecidableEq V] in
private theorem pair_inside {x y : V} {S : Finset V} (xs : x∈S) (ys : y∈S) :
    ∀ w∈s(x,y), w∈S := fun _ hw => (Sym2.mem_iff.mp hw).elim (fun h => h ▸ xs) (fun h => h ▸ ys)

private theorem palette_edge (f : J.lineGraph.Coloring (Fin d)) {x y : V} (xy : J.Adj x y) {e : J.edgeSet}
    (m : x∈e.val) (eq : f e=f ⟨s(x,y),xy⟩) : e.val=s(x,y) :=
  congrArg Subtype.val (edge_unique f m (Sym2.mem_mk_left ..) eq)

omit [DecidableEq V] in
private theorem along (f : J.lineGraph.Coloring (Fin d)) {a b : Fin d} {T : Finset V} (closed : Closed f a b T)
    {x y : V} (xy : J.Adj x y) (active : f ⟨s(x,y),xy⟩=a ∨ f ⟨s(x,y),xy⟩=b) : x∈T ↔ y∈T :=
  closed ⟨s(x,y),xy⟩ active x (Sym2.mem_mk_left ..) y (Sym2.mem_mk_right ..)

omit [DecidableEq V] in
private theorem only_leaf (f : J.lineGraph.Coloring (Fin d)) {x u : V}
    (privateEnd : ∀ w, J.Adj x w ↔ w=u) (c : Fin d) :
    hit f x c ↔ f ⟨s(x,u),(privateEnd u).mpr rfl⟩=c := by
  constructor
  · rintro ⟨e,xe,ce⟩
    exact (congrArg f (Subtype.ext (at_leaf privateEnd e xe))).symm.trans ce
  · exact fun ce => ⟨_,Sym2.mem_mk_left ..,ce⟩

/-- The helper leaf, its hub and the other specified-colour endpoint form
a complete alternating path when the helper colour is missing there. -/
noncomputable def short_arm (f : J.lineGraph.Coloring (Fin d)) {a b : Fin d} (ab : a≠b) (U : Finset V) {x u z : V}
    (leaf : ∀ w, J.Adj x w ↔ w=u) (uz : J.Adj u z)
    (blue : f ⟨s(x,u),(leaf u).mpr rfl⟩=b) (red : f ⟨s(u,z),uz⟩=a)
    (endsOut : x∉U ∧ z∉U) (absent : ¬hit f z b) : Arm f a b U u x z := by
  let S : Finset V := {x,u,z}
  have xu := (leaf u).mpr rfl
  have xb : hit f x b := (only_leaf f leaf b).mpr blue
  have xa : ¬hit f x a := fun h => ab (((only_leaf f leaf a).mp h).symm.trans blue)
  have za : hit f z a := ⟨_,Sym2.mem_mk_right ..,red⟩
  have ua : hit f u a := ⟨_,Sym2.mem_mk_left ..,red⟩
  have ub : hit f u b := ⟨_,Sym2.mem_mk_right ..,blue⟩
  have xz : x≠z := fun eq => xa (eq ▸ za)
  have bx : f ⟨s(u,x),xu.symm⟩=b := (congrArg f (Subtype.ext Sym2.eq_swap)).trans blue
  have rz : f ⟨s(z,u),uz.symm⟩=a := (congrArg f (Subtype.ext Sym2.eq_swap)).trans red
  refine ⟨S,confined f a b S ?_,?_,by simp [S],?_,xz,?_⟩
  · intro v vs e ve act w we
    obtain rfl|rfl|rfl : v=x ∨ v=u ∨ v=z := by simpa [S] using vs
    · rw [at_leaf leaf e ve] at we
      exact pair_inside (by simp [S]) (by simp [S]) w we
    · obtain ra|bl := act
      · rw [palette_edge f uz ve (ra.trans red.symm)] at we
        exact pair_inside (by simp [S]) (by simp [S]) w we
      · rw [palette_edge f xu.symm ve (bl.trans bx.symm)] at we
        exact pair_inside (by simp [S]) (by simp [S]) w we
    · obtain ra|bl := act
      · rw [palette_edge f uz.symm ve (ra.trans rz.symm)] at we
        exact pair_inside (by simp [S]) (by simp [S]) w we
      · exact (absent ⟨e,ve,bl⟩).elim
  · intro T closed v vs vt
    obtain rfl|rfl|rfl : v=x ∨ v=u ∨ v=z := by simpa [S] using vs
    · exact (along f closed xu (Or.inr blue)).mp vt
    · exact vt
    · exact (along f closed uz (Or.inl red)).mpr vt
  · intro v
    constructor
    · rintro ⟨m,odd⟩
      obtain rfl|rfl|rfl : v=x ∨ v=u ∨ v=z := by simpa [S] using m
      · exact Or.inl rfl
      · exact (odd ⟨fun _ => ub,fun _ => ua⟩).elim
      · exact Or.inr rfl
    · rintro (rfl|rfl)
      · exact ⟨by simp [S],fun eq => xa (eq.mpr xb)⟩
      · exact ⟨by simp [S],fun eq => absent (eq.mp za)⟩
  · have sub : S∩U ⊆ {u} := by
      intro v hv
      obtain ⟨m,mu⟩ := mem_inter.mp hv
      obtain rfl|rfl|rfl : v=x ∨ v=u ∨ v=z := by simpa [S] using m
      · exact (endsOut.1 mu).elim
      · simp
      · exact (endsOut.2 mu).elim
    exact (card_le_card sub).trans (by simp)

/-- When the specified edge ends at a second hub and its helper edge ends
at another private leaf, the alternating path has three edges. -/
noncomputable def long_arm (f : J.lineGraph.Coloring (Fin d)) {a b : Fin d} (ab : a≠b) (U : Finset V) {x u z y : V}
    (first : ∀ w, J.Adj x w ↔ w=u) (last : ∀ w, J.Adj y w ↔ w=z) (uz : J.Adj u z)
    (bx : f ⟨s(x,u),(first u).mpr rfl⟩=b) (rz : f ⟨s(u,z),uz⟩=a) (by' : f ⟨s(y,z),(last z).mpr rfl⟩=b)
    (endsOut : x∉U ∧ y∉U) : Arm f a b U u x y := by
  let S : Finset V := {x,u,z,y}
  have xu := (first u).mpr rfl
  have yz := (last z).mpr rfl
  have xy : x≠y := by
    intro h
    exact uz.ne ((last u).mp (h ▸ xu))
  have b₁ : f ⟨s(u,x),xu.symm⟩=b := (congrArg f (Subtype.ext Sym2.eq_swap)).trans bx
  have b₂ : f ⟨s(z,y),yz.symm⟩=b := (congrArg f (Subtype.ext Sym2.eq_swap)).trans by'
  have r₂ : f ⟨s(z,u),uz.symm⟩=a := (congrArg f (Subtype.ext Sym2.eq_swap)).trans rz
  have atX : hit f x b := (only_leaf f first b).mpr bx
  have notX : ¬hit f x a := fun h => ab (((only_leaf f first a).mp h).symm.trans bx)
  have atY : hit f y b := (only_leaf f last b).mpr by'
  have notY : ¬hit f y a := fun h => ab (((only_leaf f last a).mp h).symm.trans by')
  have bothU : hit f u a ↔ hit f u b := ⟨fun _ => ⟨_,Sym2.mem_mk_left ..,b₁⟩,fun _ => ⟨_,Sym2.mem_mk_left ..,rz⟩⟩
  have bothZ : hit f z a ↔ hit f z b := ⟨fun _ => ⟨_,Sym2.mem_mk_left ..,b₂⟩,fun _ => ⟨_,Sym2.mem_mk_left ..,r₂⟩⟩
  refine ⟨S,confined f a b S ?_,?_,by simp [S],?_,xy,?_⟩
  · intro v vs e ve act w we
    obtain rfl|rfl|rfl|rfl : v=x ∨ v=u ∨ v=z ∨ v=y := by simpa [S] using vs
    · rw [at_leaf first e ve] at we
      exact pair_inside (by simp [S]) (by simp [S]) w we
    · obtain ra|bl := act
      · rw [palette_edge f uz ve (ra.trans rz.symm)] at we
        exact pair_inside (by simp [S]) (by simp [S]) w we
      · rw [palette_edge f xu.symm ve (bl.trans b₁.symm)] at we
        exact pair_inside (by simp [S]) (by simp [S]) w we
    · obtain ra|bl := act
      · rw [palette_edge f uz.symm ve (ra.trans r₂.symm)] at we
        exact pair_inside (by simp [S]) (by simp [S]) w we
      · rw [palette_edge f yz.symm ve (bl.trans b₂.symm)] at we
        exact pair_inside (by simp [S]) (by simp [S]) w we
    · rw [at_leaf last e ve] at we
      exact pair_inside (by simp [S]) (by simp [S]) w we
  · intro T closed v vs vt
    obtain rfl|rfl|rfl|rfl : v=x ∨ v=u ∨ v=z ∨ v=y := by simpa [S] using vs
    · exact (along f closed xu (Or.inr bx)).mp vt
    · exact vt
    · exact (along f closed uz (Or.inl rz)).mpr vt
    · exact (along f closed uz (Or.inl rz)).mpr ((along f closed yz (Or.inr by')).mp vt)
  · intro v
    constructor
    · rintro ⟨m,odd⟩
      obtain rfl|rfl|rfl|rfl : v=x ∨ v=u ∨ v=z ∨ v=y := by simpa [S] using m
      · exact Or.inl rfl
      · exact (odd bothU).elim
      · exact (odd bothZ).elim
      · exact Or.inr rfl
    · rintro (rfl|rfl)
      · exact ⟨by simp [S],fun eq => notX (eq.mpr atX)⟩
      · exact ⟨by simp [S],fun eq => notY (eq.mpr atY)⟩
  · have sub : S∩U ⊆ {u,z} := by
      intro v hv
      obtain ⟨m,mu⟩ := mem_inter.mp hv
      obtain rfl|rfl|rfl|rfl : v=x ∨ v=u ∨ v=z ∨ v=y := by simpa [S] using m
      · exact (endsOut.1 mu).elim
      · simp
      · simp
      · exact (endsOut.2 mu).elim
    exact (card_le_card sub).trans (by simp [uz.ne])

end Overfull.BoundaryParity
