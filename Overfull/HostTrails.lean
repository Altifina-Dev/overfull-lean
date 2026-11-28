import Overfull.ReservePacking
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.NormNum

/-! Realizing the five auxiliary-arc trail types in Section 5.2. The two
original shores may overlap after identification in the ordinary case. -/

namespace Overfull.HostTrails
open Finset SimpleGraph

variable {V : Type*}

inductive Kind (V : Type*) where
  | cc (a b : V)
  | ac (a b : V)
  | bc (a b : V)
  | ca (a b : V)
  | cb (a b : V)
  deriving DecidableEq

def Kind.src : Kind V → V
  | .cc a _ | .ac a _ | .bc a _ | .ca a _ | .cb a _ => a

def Kind.dst : Kind V → V
  | .cc _ b | .ac _ b | .bc _ b | .ca _ b | .cb _ b => b

def Kind.valid (A B C : Finset V) : Kind V → Prop
  | .cc a b => a ∈ C ∧ b ∈ C
  | .ac a b => a ∈ A ∧ b ∈ C
  | .bc a b => a ∈ B ∧ b ∈ C
  | .ca a b => a ∈ C ∧ b ∈ A
  | .cb a b => a ∈ C ∧ b ∈ B

/-- The successive roles of the freely chosen vertices, in the prescribed
arc direction. A member of the color class supplies a palette edge. -/
def Kind.roles (A B C : Finset V) : Kind V → List (Finset V)
  | .cc _ _ => [A,B]
  | .ac _ _ => [B,C,A,B]
  | .bc _ _ => [C,A,B]
  | .ca _ _ => [A,B,C]
  | .cb _ _ => [A,B,C,A]

def edges (a : V) : List V → V → List (Sym2 V)
  | [], b => [s(a,b)]
  | x :: xs, b => s(a,x) :: edges x xs b

theorem edges_length (a b : V) (xs : List V) : (edges a xs b).length = xs.length+1 := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [edges,ih]

private theorem edge_vertex {a b v : V} {xs : List V} {e : Sym2 V}
    (he : e ∈ edges a xs b) (hv : v ∈ e) : v = a ∨ v ∈ xs ∨ v = b := by
  induction xs generalizing a with
  | nil =>
    simp only [edges,List.mem_singleton] at he
    subst e
    simpa using Sym2.mem_iff.mp hv
  | cons x xs ih =>
    rcases List.mem_cons.mp he with rfl | h
    · rcases Sym2.mem_iff.mp hv with ha | hx
      · exact Or.inl ha
      · exact Or.inr (Or.inl (List.mem_cons.mpr (Or.inl hx)))
    · rcases ih h with hx | hxs | hb
      · exact Or.inr (Or.inl (List.mem_cons.mpr (Or.inl hx)))
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ hxs))
      · exact Or.inr (Or.inr hb)

private theorem open_nodup (a b : V) (xs : List V) (simple : xs.Nodup) (apart : a ≠ b)
    (ha : a ∉ xs) (hb : b ∉ xs) : (edges a xs b).Nodup := by
  induction xs generalizing a with
  | nil => simp [edges]
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp simple
    have ax : a ≠ x := fun h => ha (h ▸ List.mem_cons_self)
    have bx : b ≠ x := fun h => hb (h ▸ List.mem_cons_self)
    refine List.nodup_cons.mpr ⟨?_,ih x rest bx.symm fresh (fun h => hb (List.mem_cons_of_mem _ h))⟩
    intro h
    rcases edge_vertex h (Sym2.mem_mk_left a x) with eq | member | eq
    · exact ax eq
    · exact ha (List.mem_cons_of_mem _ member)
    · exact apart eq

/-- The only permitted repeated vertex is the junction of a closed trail.
The two internal vertices in the shortest row prevent a doubled edge there. -/
theorem edges_nodup (a b : V) (xs : List V) (simple : xs.Nodup)
    (ha : a ∉ xs) (hb : b ∉ xs) (length : 2 ≤ xs.length) : (edges a xs b).Nodup := by
  by_cases h : a = b
  · subst b
    cases xs with
    | nil => simp at length
    | cons x xs =>
      cases xs with
      | nil => simp at length
      | cons y ys =>
        obtain ⟨hx,rest⟩ := List.nodup_cons.mp simple
        have xa : x ≠ a := fun e => ha (e ▸ List.mem_cons_self)
        refine List.nodup_cons.mpr ⟨?_,open_nodup x a (y::ys) rest xa hx
          (fun h => ha (List.mem_cons_of_mem _ h))⟩
        intro mem
        rcases List.mem_cons.mp mem with eq | mem
        · rcases Sym2.eq_iff.mp eq with eq | eq
          · exact xa eq.1.symm
          · exact ha (List.mem_cons_of_mem _ (eq.1 ▸ List.mem_cons_self))
        · rcases edge_vertex mem (Sym2.mem_mk_right a x) with h | h | h
          · exact hx (h ▸ List.mem_cons_self)
          · exact hx (List.mem_cons_of_mem _ h)
          · exact xa h
  · exact open_nodup a b xs simple h ha hb

def Steps (R : V → V → Prop) (a : V) : List V → V → Prop
  | [], b => R a b
  | x::xs, b => R a x ∧ Steps R x xs b

private theorem steps_snoc {R : V → V → Prop} {a b c : V} (xs : List V)
    (path : Steps R a xs b) (last : R b c) : Steps R a (xs ++ [b]) c := by
  induction xs generalizing a with
  | nil => exact ⟨path,last⟩
  | cons x xs ih => exact ⟨path.1,ih path.2⟩

private theorem steps_reverse {R : V → V → Prop} (sym : ∀ a b, R a b → R b a) {a b : V} (xs : List V)
    (path : Steps R a xs b) : Steps R b xs.reverse a := by
  induction xs generalizing a with
  | nil => exact sym _ _ path
  | cons x xs ih =>
    rw [List.reverse_cons]
    exact steps_snoc _ (ih path.2) (sym _ _ path.1)

private theorem steps_edges {R : V → V → Prop} {a b : V} (xs : List V) (path : Steps R a xs b)
    (S : Sym2 V → Prop) (allowed : ∀ x y, R x y → S s(x,y)) : ∀ e ∈ edges a xs b, S e := by
  induction xs generalizing a with
  | nil =>
    intro e he
    have eq : e = s(a,b) := by simpa [edges] using he
    exact eq ▸ allowed a b path
  | cons x xs ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact allowed a x path.1
    · exact ih path.2 e h

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def nbr (S : Finset V) (x : V) := S.filter (G.Adj x)

def forbiddenNeighbors (F : Finset (Sym2 V)) (x : V) : Finset V :=
  univ.filter (fun y => s(x,y) ∈ F)

/-- Numerical hypotheses on the original bipartite or ordinary graph and
its palettes. In the ordinary case use the same set for A and B. -/
structure Density (A B C : Finset V) (g h : ℕ) : Prop where
  left : g+h ≤ A.card
  right : g+h ≤ B.card
  forward : ∀ a ∈ A, g+h ≤ (nbr G B a).card
  backward : ∀ b ∈ B, g+h ≤ (nbr G A b).card
  paletteA : ∀ a ∈ A, g ≤ (nbr G C a).card
  paletteB : ∀ b ∈ B, g ≤ (nbr G C b).card
  missingA : ∀ c ∈ C, (A.filter (fun a => ¬G.Adj c a)).card ≤ h
  missingB : ∀ c ∈ C, (B.filter (fun b => ¬G.Adj c b)).card ≤ h

omit [Fintype V] [DecidableEq V] in
private theorem density_swap {A B C : Finset V} {g h : ℕ}
    (d : Density G A B C g h) : Density G B A C g h :=
  ⟨d.right,d.left,d.backward,d.forward,d.paletteB,d.paletteA,d.missingB,d.missingA⟩

private def Enough (g : ℕ) (a b : V) : List (Finset V) → Prop
  | [] => False
  | [S] => g ≤ (S.filter (fun z => G.Adj a z ∧ G.Adj b z)).card
  | S::T::rest => g ≤ (nbr G S a).card ∧ ∀ z ∈ S, Enough g z b (T::rest)

omit [Fintype V] [DecidableEq V] in
private theorem delete_holes (S : Finset V) (R : V → Prop) [DecidablePred R]
    (g h : ℕ) (large : g+h ≤ S.card) (holes : (S.filter (fun z => ¬R z)).card ≤ h) :
    g ≤ (S.filter R).card := by
  have sum := card_filter_add_card_filter_not (s := S) R
  omega

omit [Fintype V] [DecidableEq V] in
private theorem central {A B C : Finset V} {g h : ℕ} (d : Density G A B C g h)
    {c c' : V} (hc : c ∈ C) (hc' : c' ∈ C) : Enough G g c c' [A,B] := by
  refine ⟨delete_holes A (G.Adj c) g h d.left (d.missingA c hc),?_⟩
  intro x hx
  have cap : ((nbr G B x).filter (fun y => ¬ G.Adj c' y)).card ≤ h :=
    (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (d.missingB c' hc')
  have good := delete_holes (nbr G B x) (G.Adj c') g h (d.forward x hx) cap
  simpa only [Enough,nbr,filter_filter] using good

omit [Fintype V] [DecidableEq V] in
private theorem short {A B C : Finset V} {g h : ℕ} (d : Density G A B C g h)
    {u c' : V} (hu : u ∈ B) (hc' : c' ∈ C) : Enough G g u c' [C,A,B] :=
  ⟨d.paletteB u hu,fun _ hc => central G d hc hc'⟩

omit [Fintype V] [DecidableEq V] in
private theorem long {A B C : Finset V} {g h : ℕ} (d : Density G A B C g h)
    {u c' : V} (hu : u ∈ A) (hc' : c' ∈ C) : Enough G g u c' [B,C,A,B] :=
  ⟨(Nat.le_add_right g h).trans (d.forward u hu), fun _ hb => short G d hb hc'⟩

/-- Choose all internal coordinates in a prescribed order. Each new vertex
has at most two forbidden-edge neighbor sets to avoid. -/
private theorem place_word (g d : ℕ) (F : Finset (Sym2 V))
    (deg : ∀ x, (forbiddenNeighbors F x).card ≤ d) (a b : V) (roles : List (Finset V))
    (enough : Enough G g a b roles) (ban : Finset V) (space : ban.card+roles.length+2*d < g) :
    ∃ xs : List V, List.Forall₂ (fun x S => x ∈ S) xs roles ∧ xs.Nodup ∧
      (∀ x ∈ xs, x ∉ ban) ∧ Steps (fun x y => G.Adj x y ∧ s(x,y) ∉ F) a xs b := by
  classical
  induction roles generalizing a ban with
  | nil => exact enough.elim
  | cons S rest ih =>
    cases rest with
    | nil =>
      let no := ban ∪ (forbiddenNeighbors F a ∪ forbiddenNeighbors F b)
      have small : no.card < (S.filter (fun x => G.Adj a x ∧ G.Adj b x)).card := by
        have h := (card_union_le ban _).trans (Nat.add_le_add_left
          ((card_union_le _ _).trans (Nat.add_le_add (deg a) (deg b))) _)
        exact lt_of_le_of_lt h (lt_of_lt_of_le (by simp at space; omega) enough)
      obtain ⟨z,hz,free⟩ := exists_mem_notMem_of_card_lt_card small
      have f : z ∉ ban ∧ s(a,z) ∉ F ∧ s(b,z) ∉ F := by simpa [no,forbiddenNeighbors] using free
      have mem := (mem_filter.mp hz).2
      refine ⟨[z],.cons (mem_filter.mp hz).1 .nil,by simp,?_,⟨⟨mem.1,f.2.1⟩,mem.2.symm,?_⟩⟩
      · simpa using f.1
      · rw [show s(z,b) = s(b,z) from Sym2.eq_swap]
        exact f.2.2
    | cons T tail =>
      let no := ban ∪ forbiddenNeighbors F a
      have small : no.card < (nbr G S a).card := by
        apply lt_of_le_of_lt (card_union_le _ _)
        apply lt_of_lt_of_le _ enough.1
        have h := deg a
        simp at space
        omega
      obtain ⟨z,hz,free⟩ := exists_mem_notMem_of_card_lt_card small
      have f : z ∉ ban ∧ s(a,z) ∉ F := by simpa [no,forbiddenNeighbors] using free
      obtain ⟨xs,valid,simple,other,path⟩ := ih z (enough.2 z (mem_filter.mp hz).1) (insert z ban)
        (by have := card_insert_le z ban; simp at space ⊢; omega)
      refine ⟨z::xs,.cons (mem_filter.mp hz).1 valid,List.nodup_cons.mpr
        ⟨fun hx => other z hx (mem_insert_self _ _),simple⟩,?_,⟨⟨(mem_filter.mp hz).2,f.2⟩,path⟩⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact f.1
      · exact fun hb => other x h (mem_insert_of_mem hb)

/-- The realized trail has distinct edges even when its prescribed color
ends coincide. -/
structure Placed (A B C : Finset V) (r : Kind V) (xs : List V) : Prop where
  roles : List.Forall₂ (fun x S => x ∈ S) xs (r.roles A B C)
  simple : xs.Nodup
  start : r.src ∉ xs
  finish : r.dst ∉ xs
  valid : Steps G.Adj r.src xs r.dst
  trail : (edges r.src xs r.dst).Nodup

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem steps_mono {R Q : V → V → Prop} (h : ∀ a b, R a b → Q a b)
    (a b : V) (xs : List V) (s : Steps R a xs b) : Steps Q a xs b := by
  induction xs generalizing a with
  | nil => exact h a b s
  | cons z xs ih => exact ⟨h a z s.1,ih z s.2⟩

/-- Construct all five replacements from minimum degree, palette size, and
column omissions, in the designated direction. Every chosen internal vertex
avoids `ban`, and no host edge lies in `F`. -/
theorem place_one {A B C : Finset V} {g h d : ℕ} (den : Density G A B C g h)
    (r : Kind V) (valid : r.valid A B C) (ban : Finset V) (F : Finset (Sym2 V))
    (deg : ∀ x, (forbiddenNeighbors F x).card ≤ d) (space : ban.card + 6 + 2*d < g) :
    ∃ xs : List V, Placed G A B C r xs ∧ (∀ x ∈ xs, x ∉ ban) ∧
      ∀ e ∈ edges r.src xs r.dst, e ∉ F := by
  classical
  let locked := insert r.src (insert r.dst ban)
  have size : locked.card ≤ ban.card+2 := by
    apply (card_insert_le _ _).trans
    have h := card_insert_le r.dst ban
    omega
  let R (x y : V) := G.Adj x y ∧ s(x,y) ∉ F
  have symmR {x y : V} (hr : R x y) : R y x :=
    ⟨hr.1.symm,fun h => hr.2 ((Sym2.eq_swap : s(y,x) = s(x,y)) ▸ h)⟩
  let Have (a b : V) (rs : List (Finset V)) :=
    ∃ xs : List V, List.Forall₂ (fun x S => x ∈ S) xs rs ∧ xs.Nodup ∧
      (∀ x ∈ xs, x ∉ locked) ∧ Steps R a xs b
  have make (a b : V) (rs : List (Finset V)) (l : rs.length ≤ 4) (e : Enough G g a b rs) :
      Have a b rs := place_word G g d F deg a b rs e locked (by omega)
  have reverse (a b : V) (rs : List (Finset V)) (placed : Have a b rs) : Have b a rs.reverse := by
    obtain ⟨xs,role,nodup,free,path⟩ := placed
    exact ⟨xs.reverse,List.forall₂_reverse_iff.mpr role, List.nodup_reverse.mpr nodup,
      fun x hx => free x (List.mem_reverse.mp hx),steps_reverse (fun _ _ => symmR) xs path⟩
  have obtainTrail : Have r.src r.dst (r.roles A B C) := by
    cases r with
    | cc a b => exact make _ _ _ (by norm_num [Kind.roles]) (central G den valid.1 valid.2)
    | ac a b => exact make _ _ _ (by norm_num [Kind.roles]) (long G den valid.1 valid.2)
    | bc a b => exact make _ _ _ (by norm_num [Kind.roles]) (short G den valid.1 valid.2)
    | ca a b => exact reverse _ _ _ (make _ _ _ (by norm_num) (short G (density_swap G den) valid.2 valid.1))
    | cb a b => exact reverse _ _ _ (make _ _ _ (by norm_num) (long G (density_swap G den) valid.2 valid.1))
  obtain ⟨xs,role,nodup,free,path⟩ := obtainTrail
  have fst : r.src ∉ xs := fun hx => free _ hx (mem_insert_self _ _)
  have lst : r.dst ∉ xs := fun hx => free _ hx (mem_insert_of_mem (mem_insert_self _ _))
  have len : 2 ≤ xs.length := by rw [role.length_eq]; cases r <;> norm_num [Kind.roles]
  exact ⟨xs,⟨role,nodup,fst,lst,steps_mono (fun _ _ h => h.1) _ _ _ path,
    edges_nodup _ _ _ nodup fst lst len⟩,
    fun x hx h => free x hx (mem_insert_of_mem (mem_insert_of_mem h)),
    steps_edges xs path _ (fun _ _ h => h.2)⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Placed.length_le {A B C : Finset V} {r : Kind V} {xs : List V} (p : Placed G A B C r xs) :
    xs.length ≤ 4 := by rw [p.roles.length_eq]; cases r <;> norm_num [Kind.roles]

variable {E J : Type*} [DecidableEq E]

def ends (r : Kind V) : Finset V := {r.src,r.dst}

def vertices (r : Kind V) (xs : List V) : Finset V := ends r ∪ xs.toFinset

def usedEdges (r : E → Kind V) (xs : E → List V) (s : Finset E) : Finset (Sym2 V) :=
  s.biUnion (fun i => (edges (r i).src (xs i) (r i).dst).toFinset)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem vertices_of_edge (r : Kind V) (xs : List V) {e : Sym2 V} (h : e ∈ edges r.src xs r.dst)
    {v : V} (mem : v ∈ e) : v ∈ vertices r xs := by
  rcases edge_vertex h mem with h | h | h <;> simp_all [vertices,ends]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem card_vertices (r : Kind V) (xs : List V) (len : xs.length ≤ 4) : (vertices r xs).card ≤ 6 :=
  (card_union_le _ _).trans ((Nat.add_le_add (card_le_two : (ends r).card ≤ 2)
    ((List.toFinset_card_le xs).trans len)).trans (by decide))

omit [Fintype V] [DecidableRel G.Adj] in
private theorem touch_bound (r : E → Kind V) (xs : E → List V) (s : Finset E) (v : V)
    {b q : ℕ} (prescribed : (s.filter (fun i => v ∈ ends (r i))).card ≤ b)
    (load : (s.filter (fun i => v ∈ xs i)).card ≤ q) :
    (s.filter (fun i => v ∈ vertices (r i) (xs i))).card ≤ b+q := by
  classical
  have sub : s.filter (fun i => v ∈ vertices (r i) (xs i)) ⊆
      s.filter (fun i => v ∈ ends (r i)) ∪ s.filter (fun i => v ∈ xs i) := by
    intro i hi
    obtain ⟨hi,hit⟩ := mem_filter.mp hi
    rcases mem_union.mp hit with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,List.mem_toFinset.mp h⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add prescribed load))

omit [DecidableRel G.Adj] in
/-- Degree bound at every prefix of the greedy construction. A host vertex can
belong to a previous trail only as a prescribed end or as a chosen coordinate. -/
theorem occupied_degree (r : E → Kind V) (xs : E → List V) (s : Finset E)
    (F : Finset (Sym2 V)) {d q b : ℕ} (initial : ∀ v, (forbiddenNeighbors F v).card ≤ d)
    (prescribed : ∀ v, (s.filter (fun i => v ∈ ends (r i))).card ≤ b)
    (load : ∀ v, (s.filter (fun i => v ∈ xs i)).card ≤ q)
    (shortRows : ∀ i ∈ s, (xs i).length ≤ 4) (v : V) :
    (forbiddenNeighbors (F ∪ usedEdges r xs s) v).card ≤ d+6*(b+q) := by
  classical
  let touch := s.filter (fun i => v ∈ vertices (r i) (xs i))
  have bound := touch_bound r xs s v (prescribed v) (load v)
  have sub : forbiddenNeighbors (F ∪ usedEdges r xs s) v ⊆
      forbiddenNeighbors F v ∪ touch.biUnion (fun i => vertices (r i) (xs i)) := by
    intro w hw
    rcases mem_union.mp (mem_filter.mp hw).2 with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h
      have eh := List.mem_toFinset.mp hit
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_filter.mpr
        ⟨hi, vertices_of_edge (r i) (xs i) eh (Sym2.mem_mk_left v w)⟩,
        vertices_of_edge (r i) (xs i) eh (Sym2.mem_mk_right v w)⟩)
  apply (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (initial v) _))
  exact (card_biUnion_le_card_mul touch _ 6 (fun i hi =>
    card_vertices _ _ (shortRows i (mem_filter.mp hi).1))).trans (by
      simpa only [Nat.mul_comm 6] using Nat.mul_le_mul_right 6 bound)

omit [DecidableEq E] [DecidableRel G.Adj] in
private theorem busy_count (xs : E → List V) (s : Finset E) (q : ℕ) (hq : 0 < q)
    (shortRows : ∀ i ∈ s, (xs i).length ≤ 4) :
    (univ.filter (fun v : V => q ≤ (s.filter (fun i => v ∈ xs i)).card)).card ≤ 4*s.card/q := by
  classical
  let full := univ.filter (fun v : V => q ≤ (s.filter (fun i => v ∈ xs i)).card)
  apply (Nat.le_div_iff_mul_le hq).mpr
  calc
    full.card*q = ∑ _v ∈ full, q := by simp
    _ ≤ ∑ v ∈ full, (s.filter (fun i => v ∈ xs i)).card := sum_le_sum (fun v hv => (mem_filter.mp hv).2)
    _ ≤ ∑ v : V, (s.filter (fun i => v ∈ xs i)).card := sum_le_sum_of_subset (subset_univ _)
    _ = ∑ i ∈ s, (xs i).toFinset.card := by
      simp only [card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      simp [← List.mem_toFinset]
    _ ≤ ∑ _i ∈ s, 4 := sum_le_sum (fun i hi => (List.toFinset_card_le (xs i)).trans (shortRows i hi))
    _ = _ := by simp [Nat.mul_comm]

/-- Arcs which can share a listed piece with the given arc. -/
def coarcs [Fintype J] (piece : J → Finset E) (i : E) : Finset E :=
  (univ.filter (fun f => i ∈ piece f)).biUnion piece

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem coarcs_bound [Fintype J] (piece : J → Finset E) (size : ∀ f, (piece f).card ≤ 3)
    (frequency : ∀ i, (univ.filter (fun f => i ∈ piece f)).card ≤ 4) (i : E) :
    (coarcs piece i).card ≤ 12 :=
  (card_biUnion_le_card_mul _ _ 3 (fun f _ => size f)).trans (by have := frequency i; omega)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem coarcs_symm [Fintype J] (piece : J → Finset E) {i j : E} :
    j ∈ coarcs piece i → i ∈ coarcs piece j := by
  rintro h
  obtain ⟨f,hf,hj⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,hj⟩,(mem_filter.mp hf).2⟩

/-- An assignment of actual host trails, with disjoint edges globally and fresh
internal vertices inside every listed piece. -/
structure Layout [Fintype J] (A B C : Finset V) (r : E → Kind V) (piece : J → Finset E)
    (F : Finset (Sym2 V)) (q : ℕ) (s : Finset E) (xs : E → List V) : Prop where
  placed : ∀ i ∈ s, Placed G A B C (r i) (xs i)
  initial : ∀ i ∈ s, ∀ e ∈ edges (r i).src (xs i) (r i).dst, e ∉ F
  apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (edges (r i).src (xs i) (r i).dst).toFinset
    (edges (r j).src (xs j) (r j).dst).toFinset
  endpoints : ∀ i ∈ s, ∀ j ∈ coarcs piece i, Disjoint (xs i).toFinset (ends (r j))
  interiors : ∀ i ∈ s, ∀ j ∈ s, j ∈ coarcs piece i → i ≠ j → Disjoint (xs i).toFinset (xs j).toFinset
  load : ∀ v, (s.filter (fun i => v ∈ xs i)).card ≤ q

/-- Realize all requested arc replacements simultaneously. The two frequency
hypotheses concern only the prescribed finite data. At each stage forbidden
edges and heavily used vertices are counted from the already constructed trails. -/
theorem simultaneous [Fintype J] {A B C : Finset V} {g h d b q : ℕ}
    (den : Density G A B C g h) (arcs : Finset E) (r : E → Kind V) (piece : J → Finset E)
    (F : Finset (Sym2 V)) (valid : ∀ i ∈ arcs, (r i).valid A B C)
    (size : ∀ j, (piece j).card ≤ 3) (frequency : ∀ i, (univ.filter (fun j => i ∈ piece j)).card ≤ 4)
    (initial : ∀ v, (forbiddenNeighbors F v).card ≤ d)
    (prescribed : ∀ v, (arcs.filter (fun i => v ∈ ends (r i))).card ≤ b) (hq : 0 < q)
    (space : 4*arcs.card/q+72+6+2*(d+6*(b+q)) < g) :
    ∃ xs, Layout G A B C r piece F q arcs xs ∧
      (∀ v, (forbiddenNeighbors (F ∪ usedEdges r xs arcs) v).card ≤ d+6*(b+q)) := by
  classical
  have build (s : Finset E) (sub : s ⊆ arcs) : ∃ xs, Layout G A B C r piece F q s xs := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => [], ?_⟩
      constructor <;> simp
    | @insert i s fresh ih =>
      have si : s ⊆ arcs := (subset_insert _ _).trans sub
      have it := sub (mem_insert_self i s)
      obtain ⟨xs, old⟩ := ih si
      let busy := univ.filter (fun v : V => q ≤ (s.filter (fun j => v ∈ xs j)).card)
      let site (j : E) := if j ∈ s then vertices (r j) (xs j) else ends (r j)
      let guard := busy ∪ (coarcs piece i).biUnion site
      have shortRows j (hj : j ∈ s) := (old.placed j hj).length_le G
      have bc : busy.card ≤ 4*arcs.card/q :=
        (busy_count xs s q hq shortRows).trans (Nat.div_le_div_right (Nat.mul_le_mul_left 4 (card_le_card si)))
      have sc (j : E) : (site j).card ≤ 6 := by
        by_cases hj : j ∈ s
        · simpa [site,hj] using card_vertices (r j) (xs j) (shortRows j hj)
        · rw [show site j = ends (r j) by simp [site,hj]]
          unfold ends
          exact card_le_two.trans (by decide)
      have gc : guard.card ≤ 4*arcs.card/q+72 := by
        apply (card_union_le _ _).trans (Nat.add_le_add bc _)
        exact (card_biUnion_le_card_mul _ _ 6 (fun j _ => sc j)).trans (by
          have hc := coarcs_bound piece size frequency i
          omega)
      have pre (v : V) := (card_le_card (filter_subset_filter (fun j => v ∈ ends (r j)) si)).trans (prescribed v)
      have deg := occupied_degree r xs s F initial pre old.load shortRows
      obtain ⟨ys, placed, clear, safe⟩ := place_one G den (r i) (valid i it) guard
        (F ∪ usedEdges r xs s) deg (by omega)
      let next (j : E) := if j=i then ys else xs j
      have newAt : next i = ys := by simp [next]
      have oldAt (j : E) (hj : j ∈ s) : next j = xs j := by
        have ne : j ≠ i := fun h => fresh (h ▸ hj)
        simp [next,ne]
      have avoid (j : E) (hj : j ∈ coarcs piece i) : Disjoint ys.toFinset (site j) :=
        disjoint_left.mpr (fun x hx hit =>
          clear x (List.mem_toFinset.mp hx) (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,hit⟩)))
      have endSub (j : E) : ends (r j) ⊆ site j := by
        by_cases hj : j ∈ s
        · simp [site,hj,vertices]
        · simp [site,hj]
      have midSub (j : E) (hj : j ∈ s) : (xs j).toFinset ⊆ site j := by
        simp [site,hj,vertices]
      have edgeFree (j : E) (hj : j ∈ s) : Disjoint (edges (r i).src ys (r i).dst).toFinset
          (edges (r j).src (xs j) (r j).dst).toFinset := disjoint_left.mpr (fun e he hit =>
        safe e (List.mem_toFinset.mp he) (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,hit⟩)))
      refine ⟨next, ?_⟩
      constructor
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · simpa only [newAt] using placed
        · simpa only [oldAt j hj] using old.placed j hj
      · intro j hj e he
        rcases mem_insert.mp hj with rfl | hj
        · exact fun hit => safe e (newAt ▸ he) (mem_union_left _ hit)
        · exact old.initial j hj e (oldAt j hj ▸ he)
      · intro j hj k hk ne
        rcases mem_insert.mp hj with rfl | hj
        · have hk := (mem_insert.mp hk).resolve_left ne.symm
          simpa only [newAt,oldAt k hk] using edgeFree k hk
        · rcases mem_insert.mp hk with rfl | hk
          · have jOld : j ∈ s := (mem_insert.mp hj).resolve_left ne
            simpa only [newAt,oldAt j jOld] using (edgeFree j jOld).symm
          · simpa only [oldAt j hj,oldAt k hk] using old.apart j hj k hk ne
      · intro j hj k hk
        rcases mem_insert.mp hj with rfl | hj
        · simpa only [newAt] using (avoid k hk).mono_right (endSub k)
        · simpa only [oldAt j hj] using old.endpoints j hj k hk
      · intro j hj k hk together ne
        rcases mem_insert.mp hj with rfl | hj
        · have hk := (mem_insert.mp hk).resolve_left ne.symm
          simpa only [newAt,oldAt k hk] using (avoid k together).mono_right (midSub k hk)
        · rcases mem_insert.mp hk with rfl | hk
          · have jOld : j ∈ s := (mem_insert.mp hj).resolve_left ne
            simpa only [newAt,oldAt j jOld] using ((avoid j (coarcs_symm piece together)).mono_right (midSub j jOld)).symm
          · simpa only [oldAt j hj,oldAt k hk] using old.interiors j hj k hk together ne
      · intro v
        have rest : s.filter (fun j => v ∈ next j) = s.filter (fun j => v ∈ xs j) := by
          apply filter_congr
          intro j hj
          rw [oldAt j hj]
        rw [filter_insert,rest,newAt]
        split_ifs with hit
        · have low : (s.filter (fun j => v ∈ xs j)).card < q := by
            by_contra! high
            exact clear v hit (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,high⟩))
          exact (card_insert_le _ _).trans (by omega)
        · exact old.load v
  obtain ⟨xs,out⟩ := build arcs (Subset.rfl)
  exact ⟨xs,out,occupied_degree r xs arcs F initial prescribed out.load (fun j hj => (out.placed j hj).length_le G)⟩

omit [DecidableRel G.Adj] [Fintype V] in
/-- Pushing formal endpoints into the physical host multiplies their maximum
incidence by at most the largest fiber of the map (two in the ordinary lift). -/
theorem endpoint_charge_of_fibers {W : Type*} [Fintype W] [DecidableEq W]
    (arcs : Finset E) (r : E → Kind V) (π : W → V) (src dst : E → W) (k t : ℕ)
    (agree : ∀ i ∈ arcs, (r i).src = π (src i) ∧ (r i).dst = π (dst i))
    (fibers : ∀ v, (univ.filter (fun w => π w = v)).card ≤ t)
    (incidence : ∀ w, (arcs.filter (fun i => src i = w ∨ dst i = w)).card ≤ k) (v : V) :
    (arcs.filter (fun i => v ∈ ends (r i))).card ≤ t*k := by
  classical
  let fiber := univ.filter (fun w => π w = v)
  let touch (w : W) := arcs.filter (fun i => src i = w ∨ dst i = w)
  have sub : arcs.filter (fun i => v ∈ ends (r i)) ⊆ fiber.biUnion touch := by
    intro i hi
    obtain ⟨hi,hit⟩ := mem_filter.mp hi
    obtain ⟨hs,ht⟩ := agree i hi
    rcases (show v = (r i).src ∨ v = (r i).dst by simpa [ends] using hit) with h | h
    · exact mem_biUnion.mpr ⟨src i,mem_filter.mpr ⟨mem_univ _,(h.trans hs).symm⟩,
        mem_filter.mpr ⟨hi,Or.inl rfl⟩⟩
    · exact mem_biUnion.mpr ⟨dst i,mem_filter.mpr ⟨mem_univ _,(h.trans ht).symm⟩,
        mem_filter.mpr ⟨hi,Or.inr rfl⟩⟩
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul fiber touch k (fun w _ => incidence w)).trans
    (Nat.mul_le_mul_right k (fibers v)))

omit [DecidableRel G.Adj] [Fintype V] in
/-- Each original auxiliary arc contributes its physical vertices to at most
four pieces. Counting occurrences with multiplicity bounds even reservations
made separately for distinct trails in the same piece. -/
theorem listed_incidence [Fintype J] (arcs : Finset E) (r : E → Kind V) (xs : E → List V)
    (piece : J → Finset E) (b q : ℕ) (frequency : ∀ i, (univ.filter (fun j => i ∈ piece j)).card ≤ 4)
    (prescribed : ∀ v, (arcs.filter (fun i => v ∈ ends (r i))).card ≤ b)
    (load : ∀ v, (arcs.filter (fun i => v ∈ xs i)).card ≤ q) (v : V) :
    ∑ i ∈ arcs.filter (fun i => v ∈ vertices (r i) (xs i)), (univ.filter (fun j => i ∈ piece j)).card ≤ 4*(b+q) := by
  classical
  let touch := arcs.filter (fun i => v ∈ vertices (r i) (xs i))
  have bound := touch_bound r xs arcs v (prescribed v) (load v)
  calc
    ∑ i ∈ touch, _ ≤ ∑ _i ∈ touch, 4 := sum_le_sum (fun i _ => frequency i)
    _ = 4*touch.card := by simp [Nat.mul_comm]
    _ ≤ 4*(b+q) := Nat.mul_le_mul_left 4 bound

omit [DecidableEq E] [Fintype V] [DecidableRel G.Adj] in
/-- Total number of new host edges is at most five times the arc count. -/
theorem usedEdges_card_le (arcs : Finset E) (r : E → Kind V) (xs : E → List V)
    (shortRows : ∀ i ∈ arcs, (xs i).length ≤ 4) : (usedEdges r xs arcs).card ≤ 5*arcs.card := by
  rw [Nat.mul_comm]
  apply card_biUnion_le_card_mul
  intro i hi
  apply (List.toFinset_card_le _).trans
  rw [edges_length]
  have h := shortRows i hi
  omega

omit [Fintype V] [DecidableRel G.Adj] in
/-- The union returned by the construction consists of host edges avoiding
the initially reserved edges. -/
theorem Layout.hostEdges [Fintype J] {A B C : Finset V} {r : E → Kind V} {piece : J → Finset E}
    {F : Finset (Sym2 V)} {q : ℕ} {arcs : Finset E} {xs : E → List V}
    (layout : Layout G A B C r piece F q arcs xs) :
    ∀ e ∈ usedEdges r xs arcs, e ∈ G.edgeSet ∧ e ∉ F := by
  intro e he
  obtain ⟨i,hi,hit⟩ := mem_biUnion.mp he
  have mem := List.mem_toFinset.mp hit
  exact ⟨steps_edges _ (layout.placed i hi).valid (fun e => e ∈ G.edgeSet) (fun _ _ h => h) e mem,
    layout.initial i hi e mem⟩

end Overfull.HostTrails
