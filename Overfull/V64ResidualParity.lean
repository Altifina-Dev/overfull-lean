import Overfull.V64DegreeRequests
import Overfull.V64BisectionWalkLengths

/-! Parity and shore balance for the integer degree residual after
the initial bundle split, for every chosen subset of the colors. -/

namespace Overfull.V64.Marking

open Finset
open scoped Classical

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

def intDegree (H : SimpleGraph V) [DecidableRel H.Adj] (q : Sym2 V → ℤ) (x : V) : ℤ :=
  ∑ e ∈ H.incidenceFinset x, q e

theorem weighted_handshake (H : SimpleGraph V) [DecidableRel H.Adj]
    (q : Sym2 V → ℤ) (w : V → ℤ) :
    (∑ x, w x * intDegree H q x) =
      ∑ e ∈ H.edgeFinset, (∑ x ∈ e.toFinset, w x) * q e := by
  simp only [intDegree, SimpleGraph.incidenceFinset_eq_filter, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_mul]
  have eq : univ.filter (fun x => x ∈ e) = e.toFinset := by ext; simp
  rw [← eq, sum_filter]

omit [Fintype V] [DecidableEq V] in
theorem palette_double_count (P : V → Finset I) (C : Finset I) (S : Finset V) :
    (∑ x ∈ S, ((C ∩ P x).card:ℤ)) =
      ∑ i ∈ C, ((S.filter (fun x => i ∈ P x)).card:ℤ) := by
  have row (x : V) : ((C ∩ P x).card:ℤ) = ∑ i ∈ C, if i ∈ P x then 1 else 0 := by
    rw [sum_boole, filter_mem_eq_inter]
  simp_rw [row]
  rw [sum_comm]
  simp

variable (H : SimpleGraph V) [DecidableRel H.Adj]

def degreeResidual (P : V → Finset I) (C : Finset I) (q : Sym2 V → ℤ) (x : V) : ℤ :=
  ((C ∩ P x).card : ℤ) - intDegree H q x

theorem ordinary_residual_even (P : V → Finset I) (C : Finset I) (q : Sym2 V → ℤ)
    (columns : ∀ i, Even ((univ.filter (fun x => i ∈ P x)).card)) :
    Even (∑ x, degreeResidual H P C q x) := by
  have pc : Even (∑ x, ((C ∩ P x).card:ℤ)) := by
    rw [palette_double_count]
    apply Finset.even_sum
    intro i _
    obtain ⟨k, hk⟩ := columns i
    exact ⟨k, by exact_mod_cast hk⟩
  have handshake := weighted_handshake H q (fun _ => 1)
  have two (e : Sym2 V) (he : e ∈ H.edgeFinset) : (∑ _x ∈ e.toFinset, (1:ℤ)) = 2 := by
    simp [e.card_toFinset_of_not_isDiag (H.not_isDiag_of_mem_edgeFinset he)]
  simp only [one_mul] at handshake
  have degrees : Even (∑ x, intDegree H q x) := by
    rw [handshake]
    refine ⟨∑ e ∈ H.edgeFinset, q e, ?_⟩
    rw [← sum_add_distrib]
    exact sum_congr rfl fun e he => by rw [two e he, two_mul]
  simpa only [degreeResidual, sum_sub_distrib] using pc.sub degrees

theorem bipartite_residual_balance (P : V → Finset I) (C : Finset I) (q : Sym2 V → ℤ)
    (A B : Finset V) (fit : (CoreShape.bipartite A B).fits H)
    (columns : ∀ i, (A.filter (fun x => i ∈ P x)).card = (B.filter (fun x => i ∈ P x)).card) :
    (∑ x, if x ∈ B then -degreeResidual H P C q x else degreeResidual H P C q x) = 0 := by
  let w (x : V) : ℤ := if x ∈ B then -1 else 1
  obtain ⟨dis, covers, cross⟩ := fit
  have side (x : V) (ha : x ∈ A) : x ∉ B := fun hb => Finset.disjoint_left.mp dis ha hb
  have zero (e : Sym2 V) (he : e ∈ H.edgeFinset) : ∑ x ∈ e.toFinset, w x = 0 := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : H.Adj x y := SimpleGraph.mem_edgeFinset.mp he
      rw [Sym2.toFinset_mk_eq, sum_pair hxy.ne]
      rcases cross x y hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · simp [w, side _ hx, hy]
      · simp [w, side _ hy, hx]
  have degree : (∑ x, w x * intDegree H q x) = 0 := by
    rw [weighted_handshake]
    exact sum_eq_zero fun e he => by rw [zero e he, zero_mul]
  have lists : (∑ x ∈ A, ((C ∩ P x).card:ℤ)) = ∑ x ∈ B, ((C ∩ P x).card:ℤ) := by
    rw [palette_double_count, palette_double_count]
    exact sum_congr rfl fun i _ => by rw [columns i]
  have listWeight : (∑ x, w x * ((C ∩ P x).card:ℤ)) = 0 := by
    rw [← covers, sum_union dis]
    have a (x : V) (hx : x ∈ A) : w x * ((C ∩ P x).card:ℤ) = (C ∩ P x).card := by simp [w, side _ hx]
    have b (x : V) (hx : x ∈ B) : w x * ((C ∩ P x).card:ℤ) = -((C ∩ P x).card:ℤ) := by simp [w, hx]
    rw [sum_congr rfl a, sum_congr rfl b, sum_neg_distrib, lists, add_neg_cancel]
  have each (x : V) :
      (if x ∈ B then -degreeResidual H P C q x else degreeResidual H P C q x) =
        w x*((C ∩ P x).card:ℤ) - w x*intDegree H q x := by
    by_cases h : x ∈ B <;> simp [h, w, degreeResidual]
    ring
  simp_rw [each, sum_sub_distrib, degree, listWeight, sub_self]

end Overfull.V64.Marking
