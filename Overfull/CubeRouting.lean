import Overfull.Cube

/-! Lemma 5.1. The recursive cube has two copies of the lower-dimensional
cube. A routing exchanges across the first coordinate, runs the two lower
routings in parallel, and exchanges across the first coordinate again. -/

namespace Overfull.Cube

def Point : ℕ → Type
  | 0 => Unit
  | k + 1 => Point k ⊕ Point k

instance pointFintype : (k : ℕ) → Fintype (Point k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => by
    letI : Fintype (Point k) := pointFintype k
    exact inferInstanceAs (Fintype (Point k ⊕ Point k))

variable {A : Type*} [Fintype A]

abbrev Layout (k : ℕ) (A : Type*) := Point k → A → ℕ

/-- A 0/1 row is an actual set of distinct labels. -/
structure Valid {k : ℕ} (r : ℕ) (x : Layout k A) : Prop where
  one : ∀ p a, x p a ≤ 1
  row : ∀ p, ∑ a, x p a = r

def join {k : ℕ} (l r : Layout k A) : Layout (k+1) A := Sum.elim l r

/-- One simultaneous exchange on the first coordinate. Each pair keeps its
multiset of labels. Both points still have exactly r distinct labels. -/
structure Exchange {k : ℕ} (r : ℕ) (x y : Layout (k+1) A) : Prop where
  before : Valid r x
  after : Valid r y
  conserved : ∀ (p : Point k) a, x (.inl p) a + x (.inr p) a = y (.inl p) a + y (.inr p) a

/-- The losses at the left point and the losses at the right point give the
numbers of labels that actually cross in the two directions. -/
theorem Exchange.equal_traffic {k r : ℕ} {x y : Layout (k+1) A} (e : Exchange r x y)
    (p : Point k) :
    ∑ a, (x (.inl p) a - y (.inl p) a) = ∑ a, (x (.inr p) a - y (.inr p) a) := by
  have h : ∀ a, x (.inl p) a + (x (.inr p) a - y (.inr p) a) =
      y (.inl p) a + (x (.inl p) a - y (.inl p) a) := by
    intro a
    have := e.conserved p a
    omega
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun a _ => h a)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    e.before.row (.inl p), e.after.row (.inl p)] at hs
  omega

/-- The constructor order specifies the coordinate schedule
`1,...,k,k,...,1`. Both subroutings use exactly the same inner schedule. -/
inductive Routing (r : ℕ) : (k : ℕ) → Layout k A → Layout k A → Prop
  | stop (x : Layout 0 A) (legal : Valid r x) : Routing r 0 x x
  | step {k} {x y : Layout (k+1) A} {l₀ l₁ r₀ r₁ : Layout k A}
      (first : Exchange r x (join l₀ r₀))
      (left : Routing r k l₀ l₁) (right : Routing r k r₀ r₁)
      (last : Exchange r (join l₁ r₁) y) : Routing r (k+1) x y

private theorem join_valid {k r : ℕ} {l u : Layout k A} (hl : Valid r l) (hu : Valid r u) :
    Valid r (join l u) where
  one := fun p => by cases p with
    | inl j => exact hl.one j
    | inr j => exact hu.one j
  row := fun p => by cases p with
    | inl j => exact hl.row j
    | inr j => exact hu.row j

/-- Every pair of legal arrangements with the same global multiplicities
admits the coordinate exchanges of Lemma 5.1. -/
theorem route (r k : ℕ) (x y : Layout k A) (hx : Valid r x) (hy : Valid r y)
    (totals : ∀ a, ∑ p, x p a = ∑ p, y p a) : Routing r k x y := by
  induction k with
  | zero =>
    have eqxy : x = y := by
      funext p a
      cases p
      have ht := totals a
      change (∑ p : Unit, x p a) = ∑ p : Unit, y p a at ht
      simpa using ht
    simpa [← eqxy] using Routing.stop x hx
  | succ k ih =>
    let pairs (z : Layout (k+1) A) (p : Point k) (a : A) := z (.inl p) a + z (.inr p) a
    have upper (z : Layout (k+1) A) (hz : Valid r z) (p : Point k) (a : A) : pairs z p a ≤ 2 :=
      Nat.add_le_add (hz.one (.inl p) a) (hz.one (.inr p) a)
    have rows (z : Layout (k+1) A) (hz : Valid r z) (p : Point k) : ∑ a, pairs z p a = 2*r := by
      simp only [pairs, Finset.sum_add_distrib, two_mul]
      rw [hz.row (.inl p), hz.row (.inr p)]
    have splitSum (z : Layout (k+1) A) (a : A) : ∑ p, pairs z p a = ∑ p, z p a := by
      change (∑ p : Point k, (z (.inl p) a + z (.inr p) a)) =
        ∑ p : Point k ⊕ Point k, z p a
      rw [Finset.sum_add_distrib, Fintype.sum_sum_type]
    obtain ⟨s⟩ := existsHalfSplit r (pairs x) (pairs y) (upper x hx) (upper y hy)
      (rows x hx) (rows y hy) (fun a => (splitSum x a).trans ((totals a).trans (splitSum y a).symm))
    have hx₀ : Valid r s.initial0 := ⟨s.initial0_le, s.initial0_row⟩
    have hx₁ : Valid r s.initial1 := ⟨s.initial1_le, s.initial1_row⟩
    have hy₀ : Valid r s.target0 := ⟨s.target0_le, s.target0_row⟩
    have hy₁ : Valid r s.target1 := ⟨s.target1_le, s.target1_row⟩
    exact Routing.step ⟨hx, join_valid hx₀ hx₁, fun p a => (s.initial_add p a).symm⟩
      (ih _ _ hx₀ hy₀ s.col0) (ih _ _ hx₁ hy₁ s.col1)
      ⟨join_valid hy₀ hy₁, hy, s.target_add⟩

/-- Finset statement, with occurrence counts over the cube. -/
theorem route_sets [DecidableEq A] (r k : ℕ) (initial target : Point k → Finset A)
    (rows₁ : ∀ p, (initial p).card = r) (rows₂ : ∀ p, (target p).card = r)
    (totals : ∀ a, (Finset.univ.filter fun p => a ∈ initial p).card =
      (Finset.univ.filter fun p => a ∈ target p).card) :
    Routing r k (fun p a => if a ∈ initial p then 1 else 0)
      (fun p a => if a ∈ target p then 1 else 0) := by
  classical
  have valid (sets : Point k → Finset A) (rows : ∀ p, (sets p).card = r) :
      Valid r (fun p a => if a ∈ sets p then 1 else 0) := by
    constructor
    · intro p a
      split <;> decide
    · intro p
      simpa using rows p
  apply route r k _ _ (valid initial rows₁) (valid target rows₂)
  simpa using totals

end Overfull.Cube
