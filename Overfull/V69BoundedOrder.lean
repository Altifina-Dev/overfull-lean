import Overfull.V69CarrySolver
import Overfull.V69MatchingCounts
import Overfull.V69MatchingBacktrack
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Dedup
import Mathlib.Algebra.BigOperators.Fin

/-! Binary-input coloring at bounded order (Lemma 13.3). The executable
takes the binary multiplicities on unordered pairs. Its output lists
support matchings and their natural-number repetition counts. -/

namespace Overfull.V69.BoundedOrder

open Finset BinaryCarries Overfull.V64

abbrev Pair (a : ℕ) := Sym2 (Fin a)

def pairs (a : ℕ) : List (Pair a) :=
  (List.finRange a).flatMap fun i => (List.finRange a).map fun j => s(i,j)

theorem mem_pairs {a : ℕ} (p : Pair a) : p ∈ pairs a := by
  induction p using Sym2.inductionOn with
  | _ i j => exact List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨j,by simp,rfl⟩⟩

def valid {a : ℕ} (μ : Pair a → ℕ) (M : Finset (Pair a)) : Bool :=
  decide ((∀ p ∈ M, 0 < μ p) ∧ ∀ p ∈ M, ∀ q ∈ M, ∀ v : Fin a, v ∈ p → v ∈ q → p = q)

/-- Powerset specification, retained for comparing the enumeration of matching rows. -/
def powersetPatterns {a : ℕ} (μ : Pair a → ℕ) : List (Finset (Pair a)) :=
  (((pairs a).sublists.map List.toFinset).filter (valid μ)).dedup

private theorem mem_powersetPatterns {a : ℕ} (μ : Pair a → ℕ) (M : Finset (Pair a)) :
    M ∈ powersetPatterns μ ↔ valid μ M = true := by
  simp only [powersetPatterns,List.mem_dedup,List.mem_filter,List.mem_map,and_iff_right_iff_imp]
  intro _
  let sub := (pairs a).filter (fun p => decide (p ∈ M))
  refine ⟨sub,List.mem_sublists.mpr (List.filter_sublist ..),?_⟩
  ext p
  simp [sub,mem_pairs]

/-- Reverse the distinct positive pairs so the first decision concerns the last pair
in the vertex-list order. No edge copies or subsets of the pair list are materialized. -/
def livePairs {a : ℕ} (μ : Pair a → ℕ) : List (Pair a) :=
  (((pairs a).dedup).filter (fun p => 0 < μ p)).reverse

def patterns {a : ℕ} (μ : Pair a → ℕ) : List (Finset (Pair a)) :=
  Backtrack.rows (valid μ) (livePairs μ) ∅

private theorem valid_subset {a : ℕ} (μ : Pair a → ℕ) {A B : Finset (Pair a)}
    (sub : A ⊆ B) (ok : valid μ B) : valid μ A := by
  obtain ⟨pos,matchB⟩ := of_decide_eq_true ok
  exact decide_eq_true ⟨fun p hp => pos p (sub hp),fun p hp q hq => matchB p (sub hp) q (sub hq)⟩

private theorem valid_empty {a : ℕ} (μ : Pair a → ℕ) : valid μ ∅ := by simp [valid]

theorem mem_patterns {a : ℕ} (μ : Pair a → ℕ) (M : Finset (Pair a)) :
    M ∈ patterns μ ↔ valid μ M = true := by
  rw [patterns,Backtrack.mem_rows _ (valid_subset μ) _ _ _ (valid_empty μ)]
  simp only [empty_subset,empty_union,true_and,and_iff_right_iff_imp]
  intro ok p inM
  have nonzero := (of_decide_eq_true ok).1 p inM
  simpa [livePairs,mem_pairs] using nonzero

theorem patterns_nodup {a : ℕ} (μ : Pair a → ℕ) : (patterns μ).Nodup :=
  Backtrack.nodup _ (valid_subset μ) _ _ (valid_empty μ)
    (List.nodup_reverse.mpr ((List.nodup_dedup _).filter _)) (by simp)

/-- Every row of the previous powerset specification is produced exactly once. -/
theorem patterns_perm_powerset {a : ℕ} (μ : Pair a → ℕ) :
    (patterns μ).Perm (powersetPatterns μ) :=
  (List.perm_ext_iff_of_nodup (patterns_nodup μ) (List.nodup_dedup _)).mpr fun M =>
    (mem_patterns μ M).trans (mem_powersetPatterns μ M).symm

theorem patterns_eq_powerset_finset {a : ℕ} (μ : Pair a → ℕ) :
    (patterns μ).toFinset = (powersetPatterns μ).toFinset := by
  ext M
  simp [mem_patterns,mem_powersetPatterns]

theorem dimensions {a : ℕ} (μ : Pair a → ℕ) :
    (pairs a).length = a*a ∧ (patterns μ).length ≤ 2^(a*a) := by
  have n : (pairs a).length = a*a := by simp [pairs,List.length_flatMap]
  refine ⟨n,?_⟩
  apply (Backtrack.length_le ..).trans
  apply Nat.pow_le_pow_right (by decide)
  unfold livePairs
  rw [List.length_reverse]
  exact (List.length_filter_le ..).trans ((List.dedup_sublist _).length_le.trans_eq n)

variable {a : ℕ} (μ : Pair a → ℕ)

def matrix : Fin ((pairs a).length+1) → Finset (Fin (patterns μ).length) :=
  Fin.cases univ (fun i => univ.filter (fun j => (pairs a).get i ∈ (patterns μ).get j))

def rhs (D : ℕ) : Fin ((pairs a).length+1) → ℕ := Fin.cases D (fun i => μ ((pairs a).get i))

def color (D : ℕ) : Option (List (Finset (Pair a) × ℕ)) :=
  (solve (matrix μ) (rhs μ D) D).map (fun x =>
    (List.finRange (patterns μ).length).map fun i => ((patterns μ).get i, x i))

variable {E : Type*} [Fintype E] (G : Multigraph (Fin a) E)
variable (weights : ∀ p, μ p = (G.bundle p).card)
include weights

private theorem listed (M : Finset (Pair a)) :
    M ∈ patterns μ ↔ G.SupportMatching M := by
  simp only [mem_patterns,valid,decide_eq_true_eq,weights,card_pos,Multigraph.SupportMatching]

private noncomputable def index : Fin (patterns μ).length ≃ G.Pattern := by
  let f (i : Fin (patterns μ).length) : G.Pattern :=
    ⟨(patterns μ).get i,(listed μ G weights _).mp (List.get_mem ..)⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j eq
    exact (patterns_nodup μ).get_inj_iff.mp (congrArg Subtype.val eq)
  · rintro ⟨M,ok⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((listed μ G weights M).mpr ok)
    exact ⟨i,Subtype.ext hi⟩

private theorem as_counts (D : ℕ) (x : Fin (patterns μ).length → ℕ) :
    (∀ i, rowSum (matrix μ) x i = rhs μ D i) ↔
      G.MatchingCounts D (fun M => x ((index μ G weights).symm M)) := by
  classical
  let e := index μ G weights
  have entry (i) : (e i).val = (patterns μ).get i := rfl
  have total : ∑ M : G.Pattern, x (e.symm M) = ∑ j, x j := e.symm.sum_comp x
  have rows (p : Pair a) : (∑ M : G.Pattern, if p ∈ M.val then x (e.symm M) else 0) =
      ∑ j, if p ∈ (patterns μ).get j then x j else 0 := by
    rw [← e.sum_comp]
    simp [entry]
  have reindex : G.MatchingCounts D (fun M => x (e.symm M)) ↔
      ((∑ M : G.Pattern, x (e.symm M)) = D ∧
      ∀ p : Pair a, (∑ M : G.Pattern, if p ∈ M.val then x (e.symm M) else 0) = (G.bundle p).card) := by
    unfold Multigraph.MatchingCounts
    congr! 10
  rw [reindex]
  constructor
  · intro sol
    refine ⟨total.trans (sol 0),?_⟩
    intro p
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (mem_pairs p)
    rw [rows,←weights]
    simpa [rowSum,matrix,rhs,sum_filter] using sol i.succ
  · rintro ⟨ct,edges⟩ i
    refine Fin.cases (total.symm.trans ct) (fun j => ?_) i
    have eq := edges ((pairs a).get j)
    rw [rows,←weights] at eq
    simpa [rowSum,matrix,rhs,sum_filter] using eq

omit weights in
private theorem count_cap (D : ℕ) (x : Fin (patterns μ).length → ℕ)
    (sol : ∀ i, rowSum (matrix μ) x i = rhs μ D i) (j) : x j ≤ D := by
  have eq : ∑ i, x i = D := sol 0
  rw [←eq]
  exact single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ j)

/-- Exact decision on binary input, with compressed color classes as the
successful return value. -/
theorem color_isSome_iff (D : ℕ) : (color μ D).isSome ↔ G.Colorable D := by
  simp only [color,Option.isSome_map,solve_iff _ _ _ (count_cap μ D),G.colorable_iff_matchingCounts]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨_,(as_counts μ G weights D x).mp h⟩
  · rintro ⟨m,h⟩
    let e := index μ G weights
    refine ⟨m ∘ e,(as_counts μ G weights D _).mpr ?_⟩
    simpa [e,Function.comp_def] using h

/-- Read the certificate directly from the returned list. The rows are
matchings, their repetition counts add to D, and every bundle is covered
with its specified multiplicity. -/
theorem color_output {D : ℕ} {L : List (Finset (Pair a) × ℕ)} (found : color μ D = some L) :
    (∀ row ∈ L, G.SupportMatching row.1) ∧ (L.map Prod.snd).sum = D ∧
      ∀ p : Pair a, (L.map (fun row => if p ∈ row.1 then row.2 else 0)).sum = μ p := by
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp found
  have test := (solve_spec (matrix μ) D.size (rhs μ D) (fun _ => 0)).1 x hx
  have fits (i) : rowSum (matrix μ) x i = rhs μ D i := by simpa using test.1 i
  refine ⟨?_,?_,?_⟩
  · intro row mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    exact (listed μ G weights _).mp (List.get_mem ..)
  · simpa [List.map_map,←List.ofFn_eq_map,List.sum_ofFn,Function.comp_def] using
      (show (∑ j, x j) = D from fits 0)
  · intro p
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (mem_pairs p)
    simpa [List.map_map,←List.ofFn_eq_map,List.sum_ofFn,Function.comp_def,
      rowSum,matrix,rhs,sum_filter] using fits i.succ

omit weights in
/-- Uniform bound on the number of row-state/digit tests at all binary
positions. The factor multiplying the binary length depends only on order. -/
theorem candidate_tests_bound {a : ℕ} (μ : Pair a → ℕ) (D : ℕ) :
    D.size * ((allCarries ((pairs a).length+1) (patterns μ).length).length *
      (allDigits (patterns μ).length).length) ≤
      D.size * ((2^(a*a)+1)^(a*a+1) * 2^(2^(a*a))) := by
  rw [tests_per_position,(dimensions μ).1]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul
  · exact Nat.pow_le_pow_left (Nat.succ_le_succ (dimensions μ).2) _
  · exact Nat.pow_le_pow_right (by decide) (dimensions μ).2

end Overfull.V69.BoundedOrder
