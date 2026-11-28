import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-! Projection of the two sheets and of fixed-length walks in Lemma 2.1. -/

namespace Overfull.DoubleCover

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- Product coordinates on the two sheets. -/
def cover : SimpleGraph (V × Bool) where
  Adj a b := G.Adj a.1 b.1 ∧ a.2 ≠ b.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.2 rfl

instance [DecidableRel G.Adj] : DecidableRel (cover G).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Identification with mathlib's sum-coordinate bipartite double cover. -/
def coverIso : cover G ≃g G.bipartiteDoubleCover where
  toFun p := if p.2 then .inr p.1 else .inl p.1
  invFun
    | .inl v => (v, false)
    | .inr v => (v, true)
  left_inv := by rintro ⟨v, b⟩; cases b <;> rfl
  right_inv := by rintro (v | v) <;> rfl
  map_rel_iff' := by
    rintro ⟨x, b⟩ ⟨y, c⟩
    cases b <;> cases c <;> simp [cover, bipartiteDoubleCover]

def project : cover G →g G where
  toFun := Prod.fst
  map_rel' h := h.1

/-- The sheet reached after `n` steps from sheet `b`. -/
def after : ℕ → Bool → Bool
  | 0, b => b
  | n + 1, b => after n (!b)

private theorem after_two (n : ℕ) (b : Bool) : after (n+2) b = after n b := by
  simp [after]

theorem after_even (k : ℕ) (b : Bool) : after (2*k) b = b := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [Nat.mul_succ, after_two] using ih

theorem after_odd (k : ℕ) (b : Bool) : after (2*k+1) b = !b := after_even k (!b)

/-- Lift each step to the other sheet, starting at the specified copy. -/
def lift {u v : V} (p : G.Walk u v) (b : Bool) :
    (cover G).Walk (u,b) (v, after p.length b) :=
  match p with
  | .nil => .nil
  | .cons h q => .cons ⟨h, by change b ≠ !b; cases b <;> decide⟩ (lift q (!b))

theorem project_lift {u v : V} (p : G.Walk u v) (b : Bool) :
    (lift G p b).map (project G) = p := by
  induction p generalizing b with
  | nil => rfl
  | cons h q ih =>
    change Walk.cons h ((lift G q (!b)).map (project G)) = Walk.cons h q
    exact congrArg (Walk.cons h) (ih (!b))

theorem length_lift {u v : V} (p : G.Walk u v) (b : Bool) :
    (lift G p b).length = p.length := by
  induction p generalizing b with
  | nil => rfl
  | cons h q ih => exact congrArg Nat.succ (ih (!b))

private theorem eq_flip {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

/-- The sheet of each vertex along a lifted walk is determined by its index. -/
theorem sheet_getVert {u v : V × Bool} (p : (cover G).Walk u v) (i : ℕ) (hi : i ≤ p.length) :
    (p.getVert i).2 = after i u.2 := by
  induction p generalizing i with
  | nil =>
    have hi₀ : i = 0 := by simpa using hi
    subst i
    rfl
  | cons h q ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simpa only [Walk.getVert_cons_succ, after, ← eq_flip h.2] using
        ih i (by simpa using hi)

theorem endpoint_sheet {u v : V × Bool} (p : (cover G).Walk u v) :
    v.2 = after p.length u.2 := by simpa using sheet_getVert G p p.length le_rfl

theorem project_injective {u v : V × Bool} :
    Function.Injective (Walk.map (project G) : (cover G).Walk u v → _) := by
  intro p q he
  have hlen : p.length = q.length := by
    simpa only [Walk.length_map] using congrArg Walk.length he
  apply Walk.ext_getVert_le_length hlen
  intro i hi
  apply Prod.ext
  · change (project G) (p.getVert i) = (project G) (q.getVert i)
    simpa only [Walk.getVert_map] using congrArg (fun w => w.getVert i) he
  · rw [sheet_getVert G p i hi, sheet_getVert G q i (hlen ▸ hi)]

/-- Projection is a canonical bijection for any prescribed start sheet,
length and terminal base vertex. The terminal sheet is forced by parity. -/
noncomputable def fixedWalkEquiv (u v : V) (b : Bool) (n : ℕ) :
    {p : (cover G).Walk (u,b) (v,after n b) // p.length = n} ≃
      {p : G.Walk u v // p.length = n} := by
  let f (p : {p : (cover G).Walk (u,b) (v,after n b) // p.length = n}) :
      {p : G.Walk u v // p.length = n} := ⟨p.val.map (project G), (Walk.length_map ..).trans p.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q h
    exact Subtype.ext (project_injective G (congrArg Subtype.val h))
  · rintro ⟨p, hp⟩
    subst n
    exact ⟨⟨lift G p b, length_lift G p b⟩, Subtype.ext (project_lift G p b)⟩

theorem walk_count [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (u v : V) (b : Bool) (n : ℕ) :
    ((cover G).finsetWalkLength n (u,b) (v,after n b)).card = (G.finsetWalkLength n u v).card := by
  rw [← (cover G).card_set_walk_length_eq, ← G.card_set_walk_length_eq]
  exact Fintype.card_congr (fixedWalkEquiv G u v b n)

/-- Original vertices appearing on a specified sheet of a cell. -/
def shore (A : Set (V × Bool)) (b : Bool) : Set V := {v | (v,b) ∈ A}

def flip (p : V × Bool) := (p.1, !p.2)

theorem fixed_shores {A : Set (V × Bool)} (fixed : flip ⁻¹' A = A) :
    shore A false = shore A true := by
  ext v
  exact (Set.ext_iff.mp fixed (v,false)).symm

theorem exchanged_shores_disjoint {A : Set (V × Bool)} (apart : Disjoint A (flip ⁻¹' A)) :
    Disjoint (shore A false) (shore A true) := by
  apply Set.disjoint_left.mpr
  intro v hv hv'
  exact Set.disjoint_left.mp apart (show (v,false) ∈ A from hv) hv'

/-- A sheet-invariant cell is exactly the double cover of the graph induced
on its original vertices. -/
def fixedCellIso (A : Set (V × Bool)) (fixed : flip ⁻¹' A = A) :
    (cover G).induce A ≃g cover (G.induce (shore A false)) where
  toFun p := (⟨p.val.1, by
    rcases p with ⟨⟨v,b⟩,hp⟩
    cases b with
    | false => exact hp
    | true => exact (Set.ext_iff.mp (fixed_shores fixed) v).mpr hp⟩, p.val.2)
  invFun p := ⟨(p.1.val,p.2), by
    rcases p with ⟨⟨v,hv⟩,b⟩
    cases b with
    | false => exact hv
    | true => exact (Set.ext_iff.mp (fixed_shores fixed) v).mp hv⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_rel_iff' := by intros; rfl

/-- On the union of two shores, keep precisely the edges crossing from one
shore to the other. -/
def crossingGraph (P Q : Set V) : SimpleGraph (P ∪ Q : Set V) where
  Adj x y := G.Adj x.val y.val ∧
    ((x.val ∈ P ∧ y.val ∈ Q) ∨ (x.val ∈ Q ∧ y.val ∈ P))
  symm.symm _ _ h := ⟨h.1.symm, h.2.elim (fun a => Or.inr a.symm) (fun a => Or.inl a.symm)⟩
  loopless.irrefl _ h := h.1.ne rfl

private def forgetSheet (A : Set (V × Bool)) (x : A) :
    (shore A false ∪ shore A true : Set V) :=
  ⟨x.val.1, by
    rcases x with ⟨⟨v,b⟩,h⟩
    cases b with
    | false => exact Or.inl h
    | true => exact Or.inr h⟩

/-- A cell disjoint from its sheet exchange projects isomorphically onto
the crossing graph of its two disjoint projected shores. -/
noncomputable def exchangedCellIso (A : Set (V × Bool)) (apart : Disjoint A (flip ⁻¹' A)) :
    (cover G).induce A ≃g crossingGraph G (shore A false) (shore A true) := by
  let P := shore A false
  let Q := shore A true
  have dis : ∀ v ∈ P, v ∉ Q := fun _ hv => Set.disjoint_left.mp (exchanged_shores_disjoint apart) hv
  have inj : Function.Injective (forgetSheet A) := by
    rintro ⟨⟨u,b⟩,hu⟩ ⟨⟨v,c⟩,hv⟩ he
    obtain rfl : u = v := congrArg Subtype.val he
    cases b <;> cases c
    · rfl
    · exact (dis u hu hv).elim
    · exact (dis u hv hu).elim
    · rfl
  have sur : Function.Surjective (forgetSheet A) := by
    rintro ⟨v,hv | hv⟩
    · exact ⟨⟨(v,false),hv⟩,rfl⟩
    · exact ⟨⟨(v,true),hv⟩,rfl⟩
  refine ⟨Equiv.ofBijective _ ⟨inj,sur⟩, ?_⟩
  rintro ⟨⟨u,b⟩,hu⟩ ⟨⟨v,c⟩,hv⟩
  change (G.Adj u v ∧ ((u ∈ P ∧ v ∈ Q) ∨ (u ∈ Q ∧ v ∈ P))) ↔ G.Adj u v ∧ b ≠ c
  cases b <;> cases c
  · simp [show u ∉ Q from dis u hu, show v ∉ Q from dis v hv]
  · simp [show u ∈ P from hu, show v ∈ Q from hv]
  · simp [show u ∈ Q from hu, show v ∈ P from hv]
  · simp [show u ∉ P from fun h => dis u h hu, show v ∉ P from fun h => dis v h hv]

/-- Cells in distinct sheet-exchange orbits have disjoint projections. -/
theorem orbit_projections_disjoint {A B : Set (V × Bool)}
    (apart : Disjoint A B) (apartFlip : Disjoint A (flip ⁻¹' B)) :
    Disjoint (shore A false ∪ shore A true) (shore B false ∪ shore B true) := by
  apply Set.disjoint_left.mpr
  rintro v (hA | hA) (hB | hB)
  · exact Set.disjoint_left.mp apart (show (v,false) ∈ A from hA) hB
  · exact Set.disjoint_left.mp apartFlip (show (v,false) ∈ A from hA) hB
  · exact Set.disjoint_left.mp apartFlip (show (v,true) ∈ A from hA) hB
  · exact Set.disjoint_left.mp apart (show (v,true) ∈ A from hA) hB

/-- Relabel a fixed-length walk along a graph isomorphism. -/
noncomputable def walksIso {W : Type*} {H : SimpleGraph W} (e : G ≃g H) (u v : V) (n : ℕ) :
    {p : G.Walk u v // p.length = n} ≃ {q : H.Walk (e u) (e v) // q.length = n} := by
  let f (p : {p : G.Walk u v // p.length = n}) : {q : H.Walk (e u) (e v) // q.length = n} :=
    ⟨p.val.map e.toHom, (Walk.length_map ..).trans p.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q h
    exact Subtype.ext (Walk.map_injective_of_injective (f := e.toHom) e.injective u v
      (congrArg Subtype.val h))
  · rintro ⟨q,hq⟩
    let p := (q.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)
    have hp : p.length = n := by simpa [p] using hq
    refine ⟨⟨p,hp⟩, Subtype.ext ?_⟩
    change p.map e.toHom = q
    apply Walk.ext_getVert_le_length
    · exact ((Walk.length_map ..).trans hp).trans hq.symm
    · intro i _
      calc
        (p.map e.toHom).getVert i = e (p.getVert i) := Walk.getVert_map ..
        _ = e (e.symm (q.getVert i)) := by
          apply congrArg e
          exact (Walk.getVert_copy _ _ _ _).trans (Walk.getVert_map ..)
        _ = _ := e.apply_symm_apply _

/-- Endpoints in an ordinary part may project to the same vertex. This
equivalence uses the two prescribed copies even in that case. -/
noncomputable def ordinaryCellWalkEquiv (A : Set (V × Bool)) (fixed : flip ⁻¹' A = A)
    (u v : shore A false) (b : Bool) (n : ℕ) :
    {p : ((cover G).induce A).Walk ((fixedCellIso G A fixed).symm (u,b))
        ((fixedCellIso G A fixed).symm (v,after n b)) // p.length = n} ≃
      {p : (G.induce (shore A false)).Walk u v // p.length = n} :=
  (walksIso _ (fixedCellIso G A fixed).symm (u,b) (v,after n b) n).symm.trans
    (fixedWalkEquiv _ u v b n)

/-- For an exchanged pair of cells the fixed-length walks project to the
crossing graph on the two disjoint projected shores. -/
noncomputable def exchangedCellWalkEquiv (A : Set (V × Bool)) (apart : Disjoint A (flip ⁻¹' A))
    (u v : A) (n : ℕ) :
    {p : ((cover G).induce A).Walk u v // p.length = n} ≃
      {p : (crossingGraph G (shore A false) (shore A true)).Walk
        (exchangedCellIso G A apart u) (exchangedCellIso G A apart v) // p.length = n} :=
  walksIso _ (exchangedCellIso G A apart) u v n

end Overfull.DoubleCover
