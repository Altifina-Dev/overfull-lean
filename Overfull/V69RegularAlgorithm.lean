import Overfull.V69RegularAlgorithmFirst
import Overfull.V69RegularAlgorithmCuts
import Overfull.V69RegularAlgorithmComplete

/-! Theorem 13.1(2). The binary-capacity search returns a decision, a
nonempty set of deficient odd cuts, or labeled five-set obstructions.
The minimum-cut routine is passed with the specification of Lemma 13.2. -/

namespace Overfull.V69.RegularAlgorithm

open Finset Overfull.V64 Overfull.V64.Multigraph LowCut

inductive Answer (n : ℕ)
  | factorization
  | oddCuts (cuts : Finset (Shore n))
  | fiveSets (certificates : Finset (Certificate n))

def fromShores {n : ℕ} (μ : Sym2 (Fin n) → ℕ) (D : ℕ) (S : Finset (Shore n)) : Answer n :=
  let bad := badCuts μ D S
  if bad.Nonempty then .oddCuts bad else
    let cert := firstObstructions μ D S
    if cert.Nonempty then .fiveSets cert else .factorization

def regularDecision {n : ℕ} (μ : Sym2 (Fin n) → ℕ) (D : ℕ) (v : Fin n)
    (minCut : Shore n → Shore n → ℕ) : Answer n :=
  fromShores μ D (shores (enumerate minCut D v (List.finRange n)).1)

def Correct {n : ℕ} {E : Type} [Fintype E] (G : Multigraph (Fin n) E) (D : ℕ) : Answer n → Prop
  | .factorization => G.OneFactorization D
  | .oddCuts A => ¬G.OneFactorization D ∧ A.Nonempty ∧ ∀ X ∈ A, Odd X.card ∧ (G.boundaryEdges X).card < D
  | .fiveSets C => ¬G.OneFactorization D ∧ C.Nonempty ∧ ∀ c ∈ C, Witness G D c.1 c.2

open scoped Classical in
theorem regular_algorithm (edmonds : EdmondsMatchingPolytopeTheorem) (ten : PlantholtTipnisTen)
    {c : ℝ} (cp : 0<c) (c1 : c<1) : ∃ n₀ : ℕ, 0<n₀ ∧ ∀ {n D r : ℕ} {E : Type} [Fintype E]
    (G : Multigraph (Fin n) E) (μ : Sym2 (Fin n) → ℕ) (_weights : ∀ p, μ p = (G.bundle p).card)
    (v : Fin n) (minCut : Shore n → Shore n → ℕ), BinaryMinimumCut μ minCut →
    n₀ ≤ n → 0 < D → 0 < r → G.Regular D → G.MultiplicityLE r → Even n → (r:ℝ)*n ≤ (6-c)*D →
    let raw := enumerate minCut D v (List.finRange n)
    Correct G D (regularDecision μ D v minCut) ∧ raw.2 ≤ 64*n^3 ∧
      (tuples (shores raw.1)).card ≤ (64*n^2)^5 ∧
      ∀ X : Five n, (outside X).card=5 →
        (Fintype.piFinset (fun _ : PetersenVertex => cells X)).card ≤ 10^10 := by
  obtain ⟨N,_,classify⟩ := regular_structure_of_edmonds edmonds ten c cp c1
  refine ⟨max 8 N,by omega,?_⟩
  intro n D r E _ G μ weights v minCut oracle high dpos rp reg cap _even dense raw
  have large : 8 ≤ n := by omega
  have strict : r*n < 6*D := by
    have d : 0 < (D:ℝ) := by exact_mod_cast dpos
    have h : (r:ℝ)*n < 6*(D:ℝ) := by nlinarith only [dense,mul_pos cp d]
    exact_mod_cast h
  have hyp : Hypotheses G D r := .inl ⟨reg,cap,by simpa using strict⟩
  obtain ⟨list,count,queries⟩ := low_cut_list G μ weights hyp dpos large v minCut oracle
  let S := shores raw.1
  have all := shores_spec v raw.1 list
  have size := shores_count raw.1
  have bound : S.card ≤ 64*n^2 := by
    calc S.card ≤ 2*raw.1.card := size
         _ ≤ 2*(32*(n-5)*(n-6)) := Nat.mul_le_mul_left 2 count
         _ ≤ 2*(32*n*n) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul
           (Nat.mul_le_mul_left 32 (Nat.sub_le ..)) (Nat.sub_le ..))
         _ = _ := by ring
  refine ⟨?_,queries,?_,fun X eq => (search_bound S X eq).2⟩
  · change Correct G D (fromShores μ D S)
    simp only [fromShores]
    split
    next bad =>
      have prod (X) (h : X ∈ badCuts μ D S) := (badCuts_spec weights S all X).mp h
      obtain ⟨X,hX⟩ := bad
      have fail := prod X hX
      refine ⟨?_,⟨X,hX⟩,prod⟩
      intro fac
      have ok := (G.colorable_iff_oneFactorization_of_regular reg).mpr fac
      exact (Nat.not_lt_of_ge (G.odd_cut_of_regular_noOverfull reg (G.noOverfull_of_colorable ok) fail.1)) fail.2
    next clear =>
      have feas := feasible_without_bad weights reg S all (not_nonempty_iff_eq_empty.mp clear)
      split
      next found =>
        have sound (c : Certificate n) (h : c ∈ obstructions μ D S) := search_sound weights (X := c.1) (B := c.2) h feas reg
        obtain ⟨x,hx⟩ := found
        have sub := (first_spec μ D S).1
        exact ⟨(sound x (sub hx)).2,⟨x,hx⟩,fun y hy => (sound y (sub hy)).1⟩
      next missing =>
        apply (G.colorable_iff_oneFactorization_of_regular reg).mp
        by_contra no
        have cls := classify D r rp (Fin n) E G (by simpa using (show N≤n by omega)) dpos feas cap no reg (by simpa using dense)
        exact missing ((first_spec μ D S).2.mpr (search_complete weights cls (fun X _ tight =>
          (all X).mpr (G.boundary_of_tight_regular reg tight).le)))
  · simp only [tuples,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
    exact Nat.pow_le_pow_left bound _

end Overfull.V69.RegularAlgorithm
