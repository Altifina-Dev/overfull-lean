import Overfull.V64Obstructions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! Parity of an arbitrary Petersen pentagon in a perfect matching of the
support, and its consequence for factorizations with arbitrary multiplicities. -/

namespace Overfull.V64

open Finset

namespace PetersenParity

private instance (u v : PetersenVertex) : Decidable (PetersenAdjacent u v) := by
  unfold PetersenAdjacent
  split <;> infer_instance

/-- The two directions on the vertex's own pentagon and the spoke. -/
private def step (u : PetersenVertex) (direction : Fin 3) : PetersenVertex :=
  let k : Fin 5 := if u.1 then 2 else 1
  if direction = 0 then (u.1, u.2 + k)
  else if direction = 1 then (u.1, u.2 - k) else (!u.1, u.2)

private theorem directions :
    ∀ u v : PetersenVertex, PetersenAdjacent u v → ∃ k : Fin 3, step u k = v := by
  intro ⟨s,i⟩ ⟨t,j⟩
  decide +revert

private def five {α : Type*} (a b c d e : α) : Fin 5 → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e

private def partner (outer inner : Fin 5 → Fin 3) (u : PetersenVertex) : PetersenVertex :=
  step u (if u.1 then inner u.2 else outer u.2)

private def path (start : PetersenVertex) (a b c d : Fin 3) : Fin 5 → PetersenVertex :=
  let x := step start a
  let y := step x b
  let z := step y c
  five start x y z (step z d)

private def hits (p : PetersenVertex → PetersenVertex) (C : Fin 5 → PetersenVertex) : ℕ :=
  let atEdge (i : Fin 5) : ℕ := if p (C i) = C (i+1) then 1 else 0
  atEdge 0 + atEdge 1 + atEdge 2 + atEdge 3 + atEdge 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
/-- Enumerate neighbor choices on the two distinguished pentagons. Rejecting
an inconsistent outer choice first leaves only eleven outer assignments.
The involution test then leaves six perfect matchings. A start and four
steps describe every possible ordered pentagon. -/
private theorem matching_table :
    ∀ o₀ o₁ o₂ o₃ o₄ : Fin 3, let outer := five o₀ o₁ o₂ o₃ o₄
      (∀ i : Fin 5, let v := step (false, i) (outer i)
        v.1 = false → step v (outer v.2) = (false, i)) →
      ∀ t₀ t₁ t₂ t₃ t₄ : Fin 3, let inner := five t₀ t₁ t₂ t₃ t₄
      (∀ (s : Bool) (i : Fin 5), partner outer inner (partner outer inner (s,i)) = (s,i)) →
      ∀ (s : Bool) (i : Fin 5) (a b c d : Fin 3), let C := path (s,i) a b c d
      PetersenAdjacent (C 4) (C 0) → (∀ i j, C i = C j → i = j) →
      hits (partner outer inner) C % 2 = 0 := by
  decide +kernel

theorem perfectMatching_pentagon_even (p : PetersenVertex → PetersenVertex)
    (paired : ∀ u, p (p u) = u) (edge : ∀ u, PetersenAdjacent u (p u))
    (cycle : Fin 5 ↪ PetersenVertex)
    (adj : ∀ i, PetersenAdjacent (cycle i) (cycle (i+1))) :
    (∑ i, if p (cycle i) = cycle (i+1) then 1 else 0 : ℕ) % 2 = 0 := by
  choose dir correct using fun u => directions u (p u) (edge u)
  let outer := fun i => dir (false, i)
  let inner := fun i => dir (true, i)
  have tab (f : Fin 5 → Fin 3) : five (f 0) (f 1) (f 2) (f 3) (f 4) = f := by
    funext j
    fin_cases j <;> rfl
  have eq (u : PetersenVertex) : partner outer inner u = p u := by
    rcases u with ⟨b,i⟩
    cases b <;> exact correct _
  have partialPairs (i : Fin 5) :
      let v := step (false, i) (outer i)
      v.1 = false → step v (outer v.2) = (false, i) := by
    dsimp only
    intro hv
    let v := step (false, i) (outer i)
    have same : (false, v.2) = v := Prod.ext hv.symm rfl
    change step v (dir (false, v.2)) = (false, i)
    rw [same, correct, show v = p (false, i) from correct _, paired]
  obtain ⟨a, ha⟩ := directions (cycle 0) (cycle 1) (adj 0)
  obtain ⟨b, hb⟩ := directions (cycle 1) (cycle 2) (adj 1)
  obtain ⟨c, hc⟩ := directions (cycle 2) (cycle 3) (adj 2)
  obtain ⟨d, hd⟩ := directions (cycle 3) (cycle 4) (adj 3)
  have seqEq : path (cycle 0) a b c d = cycle := by
    funext i
    fin_cases i <;> simp [path, five, ha, hb, hc, hd]
  have outerTable := matching_table (outer 0) (outer 1) (outer 2) (outer 3) (outer 4)
  simp only [tab] at outerTable
  have innerTable := outerTable partialPairs (inner 0) (inner 1) (inner 2) (inner 3) (inner 4)
  simp only [tab] at innerTable
  have table := innerTable (fun _ _ => by simp only [eq, paired])
    (cycle 0).1 (cycle 0).2 a b c d
  rw [seqEq] at table
  have sumFive (g : Fin 5 → ℕ) : (∑ i, g i) = g 0 + g 1 + g 2 + g 3 + g 4 := by
    simp [Fin.sum_univ_succ, Nat.add_assoc]
  rw [sumFive]
  simpa only [hits, eq] using table (adj 4) (fun _ _ h => cycle.injective h)

end PetersenParity

namespace Multigraph

variable {V E : Type*} [DecidableEq V] (R : Multigraph V E)

private def opposite (u : V) (e : E) : V :=
  if u = (R.ends e).1 then (R.ends e).2 else (R.ends e).1

private theorem joins_iff_opposite (u v : V) (e : E) :
    R.Joins u v e ↔ R.Incident u e ∧ R.opposite u e = v := by
  obtain ⟨x, y, he⟩ : ∃ x y, R.ends e = (x,y) := ⟨_, _, rfl⟩
  have distinct : x ≠ y := by simpa [he] using R.loopless e
  simp only [Joins, Incident, opposite, he, Prod.mk.injEq]
  split <;> grind

/-- Count each bundle by the color of its unique incident edge at u. The
partner map for each color is an involution on adjacent support vertices. -/
theorem multiplicity_of_oneFactorization [Fintype E] {D : ℕ}
    (factor : R.OneFactorization D) :
    ∃ p : Fin D → V → V,
      (∀ c u, p c (p c u) = u) ∧ (∀ c u, 0 < R.multiplicity u (p c u)) ∧
      ∀ u v, R.multiplicity u v = ∑ c, if p c u = v then 1 else 0 := by
  classical
  obtain ⟨color, proper, covers⟩ := factor
  choose atVertex incident colored using covers
  let p := fun c u => R.opposite u (atVertex u c)
  have joins (u c) : R.Joins u (p c u) (atVertex u c) :=
    (R.joins_iff_opposite _ _ _).mpr ⟨incident u c, rfl⟩
  refine ⟨p, ?_, ?_, ?_⟩
  · intro c u
    have reversed : R.Joins (p c u) u (atVertex u c) := (joins u c).symm
    obtain ⟨atOther, other⟩ := (R.joins_iff_opposite _ _ _).mp reversed
    have same := proper (incident (p c u) c) atOther ((colored _ c).trans (colored u c).symm)
    exact (congrArg (R.opposite (p c u)) same).trans other
  · intro c u
    exact card_pos.mpr ⟨atVertex u c, mem_filter.mpr ⟨mem_univ _, joins u c⟩⟩
  · intro u v
    let F := R.parallelEdges u v
    calc
      R.multiplicity u v = ∑ c, (F.filter fun e => color e = c).card :=
        card_eq_sum_card_fiberwise fun _ _ => mem_univ _
      _ = _ := by
        apply sum_congr rfl
        intro c _
        have ident (e) (he : e ∈ F.filter fun t => color t = c) :
            e = atVertex u c ∧ p c u = v := by
          obtain ⟨inF, col⟩ := mem_filter.mp he
          obtain ⟨inc, opp⟩ := (R.joins_iff_opposite _ _ _).mp (mem_filter.mp inF).2
          have same := proper inc (incident u c) (col.trans (colored u c).symm)
          exact ⟨same, (congrArg (R.opposite u) same.symm).trans opp⟩
        by_cases target : p c u = v
        · have singleton : (F.filter fun t => color t = c) = {atVertex u c} := by
            ext e
            constructor
            · exact fun he => mem_singleton.mpr (ident e he).1
            · intro he
              obtain rfl := mem_singleton.mp he
              exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, target ▸ joins u c⟩, colored u c⟩
          simp [singleton, target]
        · have empty : (F.filter fun t => color t = c) = ∅ :=
            eq_empty_iff_forall_notMem.mpr fun e he => target (ident e he).2
          simp [empty, target]

end Multigraph

/-- Every regular weighted Petersen obstruction in v64 lacks a
degree-coloring. Parallel copies on all fifteen pairs may vary. -/
theorem PetersenObstruction.not_colorable {E : Type*} [Fintype E] {D : ℕ}
    {R : Multigraph PetersenVertex E} (obstruction : PetersenObstruction R D) :
    ¬ R.Colorable D := by
  classical
  rintro coloring
  obtain ⟨_, regular, support, cycle, cycleEdges, odd⟩ := obstruction
  obtain ⟨p, paired, used, weights⟩ := R.multiplicity_of_oneFactorization
    ((R.colorable_iff_oneFactorization_of_regular regular).mp coloring)
  have div : 2 ∣ ∑ i, R.multiplicity (cycle i) (cycle (i+1)) := by
    simp_rw [weights]
    rw [sum_comm]
    apply dvd_sum
    intro c _
    exact Nat.dvd_of_mod_eq_zero (PetersenParity.perfectMatching_pentagon_even (p c)
      (paired c) (fun u => (support u _).mp (used c u)) cycle cycleEdges)
  obtain ⟨k, hk⟩ := odd
  omega

end Overfull.V64
