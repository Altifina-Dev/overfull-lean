import Overfull.RepairFive

/-! Compatible edge copies in §4.1 and the obstruction to deleting a
four-cycle in a positively weighted pair of complementary pentagons. -/

namespace Overfull.CircuitReduction

/-- All copies in a parallel class use the same forbidden part at this end. -/
def Constant {E P : Type*} (p : E → P) : Prop := ∀ a b, p a = p b

/-- If any two parallel copies make an incompatible digon, at least one of
their endpoint-part maps is constant on the whole parallel class. -/
theorem constant_at_one_end {E P Q : Type*} (p : E → P) (q : E → Q)
    (noDigon : ∀ a b, p a = p b ∨ q a = q b) : Constant p ∨ Constant q := by
  classical
  by_cases hc : Constant p
  · exact Or.inl hc
  obtain ⟨a, b, hab⟩ : ∃ a b, p a ≠ p b := by simpa [Constant] using hc
  have eq := (noDigon a b).resolve_left hab
  have all (x : E) : q x = q a := by
    by_contra h
    have notB : q x ≠ q b := fun e => h (e.trans eq.symm)
    exact hab (((noDigon x a).resolve_right h).symm.trans ((noDigon x b).resolve_right notB))
  exact Or.inr fun x y => (all x).trans (all y).symm

/-- Two corner choices for the same parallel class can be reconciled
whenever one endpoint-part map is constant. -/
private theorem combine {E P Q : Type*} (p : E → P) (q : E → Q)
    (one : Constant p ∨ Constant q) (a b : E) : ∃ x, p x = p a ∧ q x = q b := by
  rcases one with h | h
  · exact ⟨b, h _ _, rfl⟩
  · exact ⟨a, rfl, h _ _⟩

/-- A blocked corner means that every copy of one incident class and every
copy of the other belong to the same part at their common label. -/
def Blocked {E D P : Type*} (p : E → P) (q : D → P) : Prop := ∀ a b, p a = q b

/-- For arbitrary, unbounded parallel classes, failure to choose a
compatible triangle forces an entire blocked corner, once compatible
digons have been ruled out. The three incidence-part types may differ. -/
theorem triangle_iff {A B C P Q R : Type*}
    (ap : A → P) (aq : A → Q) (bq : B → Q) (br : B → R) (cr : C → R) (cp : C → P)
    (noA : ∀ x y, ap x = ap y ∨ aq x = aq y)
    (noB : ∀ x y, bq x = bq y ∨ br x = br y)
    (noC : ∀ x y, cr x = cr y ∨ cp x = cp y) :
    (∃ a b c, ap a ≠ cp c ∧ aq a ≠ bq b ∧ br b ≠ cr c) ↔
      ¬ Blocked ap cp ∧ ¬ Blocked aq bq ∧ ¬ Blocked br cr := by
  classical
  constructor
  · rintro ⟨a,b,c,hp,hq,hr⟩
    exact ⟨fun h => hp (h a c), fun h => hq (h a b), fun h => hr (h b c)⟩
  · rintro ⟨hp,hq,hr⟩
    obtain ⟨a₁,c₂,hp⟩ : ∃ a c, ap a ≠ cp c := by simpa [Blocked] using hp
    obtain ⟨a₂,b₁,hq⟩ : ∃ a b, aq a ≠ bq b := by simpa [Blocked] using hq
    obtain ⟨b₂,c₁,hr⟩ : ∃ b c, br b ≠ cr c := by simpa [Blocked] using hr
    obtain ⟨a,ha₁,ha₂⟩ := combine ap aq (constant_at_one_end ap aq noA) a₁ a₂
    obtain ⟨b,hb₁,hb₂⟩ := combine bq br (constant_at_one_end bq br noB) b₁ b₂
    obtain ⟨c,hc₁,hc₂⟩ := combine cr cp (constant_at_one_end cr cp noC) c₁ c₂
    exact ⟨a,b,c, by simpa only [ha₁,hc₂] using hp, by simpa only [ha₂,hb₁] using hq,
      by simpa only [hb₂,hc₁] using hr⟩

/-- The three vertices of a triangle have exactly one blocked corner. -/
def OneCorner (x y z : Prop) : Prop :=
  (x ∧ ¬y ∧ ¬z) ∨ (¬x ∧ y ∧ ¬z) ∨ (¬x ∧ ¬y ∧ z)

private theorem align_signs : ∀ a b c d e f : Bool,
    OneCorner (a = f) (b = c) (d = e) →
      (a ^^ (f != e)) = (b ^^ (c != d)) := by unfold OneCorner; decide

/-- Suppose each label has been split into two groups, numbered locally by
arbitrary Boolean signs. The unique blocked corner property lets one swap
the two groups at chosen labels so both ends give every edge the same color. -/
theorem align_parts {V : Type*} (sign : V → V → Bool) (root : V)
    (unique : ∀ x y z, x ≠ y → y ≠ z → z ≠ x →
      OneCorner (sign x y = sign x z) (sign y x = sign y z) (sign z y = sign z x)) :
    ∃ flip : V → Bool, ∀ x y, (sign x y ^^ flip x) = (sign y x ^^ flip y) := by
  refine ⟨fun x => sign x root != sign root x, ?_⟩
  intro x y
  change (sign x y ^^ (sign x root != sign root x)) = (sign y x ^^ (sign y root != sign root y))
  by_cases same : x = y
  · subst y; rfl
  by_cases hx : x = root
  · subst x
    cases sign root root <;> cases sign root y <;> cases sign y root <;> rfl
  by_cases hy : y = root
  · subst y
    cases sign root root <;> cases sign root x <;> cases sign x root <;> rfl
  exact align_signs _ _ _ _ _ _ (unique x y root same hy (Ne.symm hx))

open Finset Overfull.RepairFive

def removed (i : Label) (e : Edge) : ℕ := if fourCycle i e then 1 else 0

def removeCycle (w : Edge → ℕ) (i : Label) (e : Edge) : ℕ := w e - removed i e

private theorem mass_add (u v : Edge → ℕ) (p : Edge → Bool) :
    mass (fun e => u e + v e) p = mass u p + mass v p := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  cases p e <;> simp

theorem removal_slack (w : Edge → ℕ) (positive : ∀ e, 0 < w e)
    (i : Label) (s : Label → Bool) (v : Label) (b : Bool) :
    cutSlack (removeCycle w i) s v b + cutSlack (removed i) s v b = cutSlack w s v b := by
  have eq : (fun e => removeCycle w i e + removed i e) = w := by
    funext e
    apply Nat.sub_add_cancel
    have h := positive e
    unfold removed
    split <;> omega
  conv_rhs => rw [← eq]
  simp only [cutSlack, mass_add, Nat.cast_add]
  omega

/-- Integer-weighted cut identities below are obtained from pointwise
checks on the ten edge classes. -/
private def bit (x : Bool) : ℤ := if x then 1 else 0

private def coeff (s : Label → Bool) (v : Label) (b : Bool) (e : Edge) : ℤ :=
  bit (cut s e) - 2 * bit (cut s e && part v b e)

private theorem linear_mass (w : Edge → ℕ) (p : Edge → Bool) :
    (mass w p : ℤ) = ∑ e, (w e : ℤ) * bit (p e) := by
  simp only [mass, Nat.cast_sum]
  apply sum_congr rfl
  intro e _
  cases p e <;> simp [bit]

private theorem linear_slack (w : Edge → ℕ) (s : Label → Bool) (v : Label) (b : Bool) :
    cutSlack w s v b = ∑ e, (w e : ℤ) * coeff s v b e := by
  simp only [cutSlack, linear_mass, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  simp only [coeff, Int.mul_sub, ← Int.mul_assoc]
  rw [Int.mul_comm 2 (w e : ℤ)]

private abbrev Mask := Bool × Bool × Bool × Bool × Bool
private def sides (m : Mask) (v : Label) : Bool :=
  match v.val with
  | 0 => m.1
  | 1 => m.2.1
  | 2 => m.2.2.1
  | 3 => m.2.2.2.1
  | _ => m.2.2.2.2

private theorem represent (s : Label → Bool) : sides (s 0,s 1,s 2,s 3,s 4) = s := by
  funext v
  fin_cases v <;> rfl

/-- A nontrivial cut isolating the tested label. -/
def ownCut (s : Label → Bool) (v : Label) : Bool :=
  (List.finRange 5).all (fun x => x == v || s x != s v)

/-- Either side of a nontrivial cut can be used in the inequalities. -/
def nontrivial (s : Label → Bool) : Bool :=
  (List.finRange 5).any (fun x => s x != s 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem loss_table : ∀ (i : Label) (m : Mask) (v : Label) (b : Bool),
    let s := sides m
    let δ := cutSlack (removed i) s v b
    (ownCut s v = true ∨ nontrivial s = false → δ = 0) ∧
    (2 < δ → δ = 4 ∧ v = i ∧
      (isolates i b s = true ∨ ∀ e, coeff s i b e = bit (cut s e)) ) := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem correct_coeff : ∀ (i : Label) (m : Mask) (b : Bool),
    isolates i b (sides m) = true → ∀ e,
      coeff (sides m) i b e = bit (fourCycle i e) - bit (part i b e) := by decide

set_option maxRecDepth 20000 in
private theorem unit_cut : ∀ (m : Mask), nontrivial (sides m) = true →
    4 ≤ mass (fun _ => 1) (cut (sides m)) := by decide

private def inner (s : Label → Bool) (e : Edge) : Bool := s (tail e) && s (head e)

private def selected (s : Label → Bool) (b : Bool) (e : Edge) : ℤ :=
  ∑ i : Label, if s i then bit (part i b e) else 0

set_option maxRecDepth 20000 in
private theorem degree_coeff : ∀ (m : Mask) (e : Edge),
    selected (sides m) true e + selected (sides m) false e =
      bit (cut (sides m) e) + 2 * bit (inner (sides m) e) := by decide

private theorem side_degrees (w : Edge → ℕ) (s : Label → Bool) (b : Bool) :
    (∑ i, if s i then (mass w (part i b) : ℤ) else 0) = ∑ e, (w e : ℤ) * selected s b e := by
  calc
    _ = ∑ i, ∑ e, (w e : ℤ) * (if s i then bit (part i b e) else 0) := by
      apply sum_congr rfl
      intro i _
      cases s i <;> simp [linear_mass]
    _ = _ := by rw [sum_comm]; simp only [selected, mul_sum]

/-- Equal red and blue degrees make every cut even. In particular all
cut slacks are even before any of the five deletion tests. -/
theorem even_slack (w : Edge → ℕ)
    (balanced : ∀ i, mass w (part i true) = mass w (part i false))
    (s : Label → Bool) (v : Label) (b : Bool) : Even (cutSlack w s v b) := by
  have both : (∑ i, if s i then (mass w (part i true) : ℤ) else 0) +
      (∑ i, if s i then (mass w (part i false) : ℤ) else 0) =
      (mass w (cut s) : ℤ) + 2 * mass w (inner s) := by
    rw [side_degrees, side_degrees, linear_mass, linear_mass, mul_sum,
      ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    have hc := degree_coeff (s 0,s 1,s 2,s 3,s 4) e
    rw [represent] at hc
    rw [← Int.mul_add, hc, Int.mul_add]
    ac_rfl
  simp only [balanced] at both
  refine ⟨(∑ i, if s i then (mass w (part i false) : ℤ) else 0) -
    mass w (inner s) - mass w (fun e => cut s e && part v b e), ?_⟩
  unfold cutSlack
  omega

private theorem mass_mono (w z : Edge → ℕ) (le : ∀ e, w e ≤ z e) (p : Edge → Bool) :
    mass w p ≤ mass z p := by
  apply sum_le_sum
  intro e _
  cases p e <;> simp [le]

/-- When deleting the four-cycle violates a cut, all four of its edges
are charged to the loss, and the only possible test is at the omitted
label on the cut isolating the tested part's neighbor pair. -/
theorem failed_deletion (w : Edge → ℕ) (positive : ∀ e, 0 < w e)
    (admissible : ∀ s v b, 0 ≤ cutSlack w s v b)
    (margin : ∀ s v b, nontrivial s = true → ownCut s v = false → 2 ≤ cutSlack w s v b)
    (even : ∀ s v b, Even (cutSlack w s v b)) (i : Label)
    (s : Label → Bool) (v : Label) (b : Bool) (fails : cutSlack (removeCycle w i) s v b < 0) :
    v = i ∧ isolates i b s = true ∧ cutSlack w s v b = 2 := by
  have hδ := removal_slack w positive i s v b
  have ha := admissible s v b
  have ht := loss_table i (s 0,s 1,s 2,s 3,s 4) v b
  simp only [represent] at ht
  have hn : nontrivial s = true := by
    cases h : nontrivial s
    · have := ht.1 (Or.inr h); omega
    · rfl
  have ho : ownCut s v = false := by
    cases h : ownCut s v
    · rfl
    · have := ht.1 (Or.inl h); omega
  have hm := margin s v b hn ho
  obtain ⟨loss, rfl, cases'⟩ := ht.2 (by omega)
  obtain ⟨k,hk⟩ := even s v b
  have slack : cutSlack w s v b = 2 := by omega
  refine ⟨rfl, ?_, slack⟩
  rcases cases' with good | bad
  · exact good
  · have eq : cutSlack w s v b = (mass w (cut s) : ℤ) := by
      simp only [linear_slack, linear_mass, bad]
    have hu := unit_cut (s 0,s 1,s 2,s 3,s 4)
    rw [represent] at hu
    have hlow := (hu hn).trans (mass_mono (fun _ => 1) w positive (cut s))
    omega

/-- The five failed deletions force multiplicity one on every one of the
ten classes, for arbitrary positive multiplicities. -/
theorem irreducible_multiplicity_one (w : Edge → ℕ) (positive : ∀ e, 0 < w e)
    (balanced : ∀ i, mass w (part i true) = mass w (part i false))
    (admissible : ∀ s v b, 0 ≤ cutSlack w s v b)
    (strict : ∀ s v b, nontrivial s = true → ownCut s v = false → 0 < cutSlack w s v b)
    (irreducible : ∀ i, ∃ s v b, cutSlack (removeCycle w i) s v b < 0) :
    ∀ e, w e = 1 := by
  apply multiplicity_one w positive balanced
  have even := even_slack w balanced
  have margin (s v b) (hn : nontrivial s = true) (ho : ownCut s v = false) :
      2 ≤ cutSlack w s v b := by
    have pos := strict s v b hn ho
    obtain ⟨k,hk⟩ := even s v b
    omega
  intro i
  obtain ⟨s,v,b,fail⟩ := irreducible i
  obtain ⟨rfl, isolated, slack⟩ := failed_deletion w positive admissible margin even i s v b fail
  have hc := correct_coeff v (s 0,s 1,s 2,s 3,s 4) b
  rw [represent] at hc
  have eq : cutSlack w s v b = (mass w (fourCycle v) : ℤ) - mass w (part v b) := by
    simp only [linear_slack, linear_mass, hc isolated, Int.mul_sub, sum_sub_distrib]
  cases b <;> have := balanced v <;> omega

end Overfull.CircuitReduction
