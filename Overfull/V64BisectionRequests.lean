import Overfull.V64ResidualParity
import Overfull.V64BisectionOrder

/-! The actual residual after the initial division can be paired at
the permitted endpoints, and the number of pairs is at most m times
the maximum request count at a vertex. -/

namespace Overfull.V64.Marking

open Finset
open scoped Classical

variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]

def balancedColumns (P : V → Finset I) : CoreShape V → Prop
  | .ordinary => ∀ i, Even ((univ.filter (fun v => i ∈ P v)).card)
  | .bipartite A B => ∀ i, (A.filter (fun v => i ∈ P v)).card = (B.filter (fun v => i ∈ P v)).card

theorem shaped_pairing (H : SimpleGraph V) [DecidableRel H.Adj] (S : CoreShape V)
    (fit : S.fits H) (q : Sym2 V → ℤ) (P : V → Finset I) (C : Finset I)
    (columns : balancedColumns P S) :
    let g := degreeResidual H P C q
    ∃ n : ℕ, ∃ E : (Fin n ⊕ Fin n) ≃ Ticket g, ∀ i,
      let u := (E (.inl i)).1
      let v := (E (.inr i)).1
      correctionEndpoints S (decide (requestMark g u = requestMark g v)) u v := by
  let g := degreeResidual H P C q
  cases S with
  | ordinary =>
    obtain ⟨n, ⟨E⟩⟩ := ordinary_pairing g (ordinary_residual_even H P C q columns)
    exact ⟨n, E, fun _ => trivial⟩
  | bipartite A B =>
    let shore (x : V) := decide (x ∈ B)
    have balance := bipartite_residual_balance H P C q A B fit columns
    have signed : (∑ x, if shore x then -g x else g x) = 0 := by
      simpa only [shore, decide_eq_true_eq, g] using balance
    obtain ⟨n, E, opp⟩ := bipartite_pairing g shore signed
    refine ⟨n, E, fun i => ?_⟩
    let u := (E (.inl i)).1
    let v := (E (.inr i)).1
    have hu : u ∈ A ∨ u ∈ B := mem_union.mp (fit.2.1 ▸ mem_univ u)
    have hv : v ∈ A ∨ v ∈ B := mem_union.mp (fit.2.1 ▸ mem_univ v)
    have ob := opp i
    change (requestMark g u != shore u) ≠ (requestMark g v != shore v) at ob
    change correctionEndpoints (.bipartite A B) (decide (requestMark g u = requestMark g v)) u v
    cases hp : requestMark g u <;> cases hq : requestMark g v
      <;> by_cases ub : u ∈ B <;> by_cases vb : v ∈ B
      <;> simp [shore, hp, hq, ub, vb, correctionEndpoints] at ob ⊢ <;> tauto

omit [DecidableEq V] in
theorem pair_count_bound {g : V → ℤ} {n m h : ℕ} (E : (Fin n ⊕ Fin n) ≃ Ticket g)
    (size : Fintype.card V ≤ 2*m) (cap : ∀ x, (g x).natAbs ≤ h) : n ≤ m*h := by
  have count := Fintype.card_congr E
  rw [Fintype.card_sum, Fintype.card_fin, ticket_count] at count
  have bound : (∑ x, (g x).natAbs) ≤ Fintype.card V*h := by
    simpa using sum_le_sum (s := univ) (fun x _ => cap x)
  have full : n+n ≤ 2*(m*h) := by
    rw [count, ← Nat.mul_assoc]
    exact bound.trans (Nat.mul_le_mul_right _ size)
  omega

omit [DecidableEq V] in
theorem initial_residual_bound (H : SimpleGraph V) [DecidableRel H.Adj] (q : Sym2 V → ℕ)
    (σ : Sym2 V → Bool) (P : V → Finset I) (C : Finset I) (m : ℕ)
    (rows : ∀ x, (P x).card = ∑ e ∈ H.incidenceFinset x, q e)
    (pal : ∀ x, |((C ∩ P x).card:ℝ) - (P x).card/2| < degreeTolerance m)
    (degs : ∀ x, |initialDegree (H.incidenceFinset x) q σ -
      (∑ e ∈ H.incidenceFinset x, (q e:ℝ))/2| < degreeTolerance m) (x : V) :
    (degreeResidual H P C (fun e => (firstCount (q e) (σ e) false:ℤ)) x).natAbs ≤ requestCap m := by
  let g := degreeResidual H P C (fun e => (firstCount (q e) (σ e) false:ℤ)) x
  have row : ((P x).card:ℝ) = ∑ e ∈ H.incidenceFinset x, (q e:ℝ) := by exact_mod_cast rows x
  have eq : (g:ℝ) = ((C ∩ P x).card:ℝ) - initialDegree (H.incidenceFinset x) q σ := by
    simp [g, degreeResidual, intDegree, initialDegree]
  have h₁ := pal x
  have h₂ := degs x
  rw [← row] at h₂
  have lo : |(g:ℝ)| ≤ 2*degreeTolerance m := by
    rw [eq, abs_le]
    obtain ⟨l₁, u₁⟩ := abs_lt.mp h₁
    obtain ⟨l₂, u₂⟩ := abs_lt.mp h₂
    constructor <;> linarith
  have up : |(g:ℝ)| ≤ requestCap m := lo.trans (Nat.le_ceil _)
  exact_mod_cast (show ((g.natAbs:ℕ):ℝ) ≤ requestCap m by simpa using up)

end Overfull.V64.Marking
