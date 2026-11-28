import Overfull.PackingError
import Overfull.ReservePacking
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Simultaneous random choice of the preliminary reserve in Section 5.
The probability calculations use the explicit finite product on edge decisions. -/

namespace Overfull.RandomReserve
open Finset

variable {E I : Type*} [Fintype E] [DecidableEq E]

private noncomputable def atom (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

/-- Probability mass of one complete pattern of independently selected edges. -/
noncomputable def mass (p : ℝ) (ω : E → Bool) : ℝ := ∏ e, atom p (ω e)

omit [DecidableEq E] in
theorem mass_nonneg (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (ω : E → Bool) : 0 ≤ mass p ω := by
  apply prod_nonneg
  intro e _
  cases h : ω e <;> simp [atom, hp, hp']

private noncomputable def bit (b : Bool) : ℝ := if b then 1 else 0

private noncomputable def monomial (ω : E → Bool) (S : Finset E) : ℝ := ∏ e ∈ S, bit (ω e)

def selected (ω : E → Bool) : Finset E := univ.filter (fun e => ω e = true)

private theorem monomial_iff (ω : E → Bool) (S : Finset E) :
    monomial ω S = if S ⊆ selected ω then 1 else 0 := by
  unfold monomial bit
  rw [prod_boole]
  have eq : (∀ e ∈ S, ω e = true) ↔ S ⊆ selected ω := by simp [selected, subset_iff]
  simp only [eq]

/-- Every fixed edge set is present with probability `p^|S|`. -/
theorem monomial_mean (p : ℝ) (S : Finset E) :
    (∑ ω, mass p ω * monomial ω S) = p^S.card := by
  classical
  let f (e : E) (b : Bool) := atom p b * (if e ∈ S then bit b else 1)
  have hfactor (ω : E → Bool) : mass p ω * monomial ω S = ∏ e, f e (ω e) := by
    have hS : univ.filter (fun e : E => e ∈ S) = S := by ext; simp
    simp only [f, prod_mul_distrib, mass, monomial]
    rw [← prod_filter, hS]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum f]
  have single (e : E) : ∑ b : Bool, f e b = if e ∈ S then p else 1 := by
    by_cases h : e ∈ S <;> simp [f, atom, bit, h]
  simp_rw [single]
  rw [← prod_filter]
  simp

theorem total_mass (p : ℝ) : (∑ ω : E → Bool, mass p ω) = 1 := by
  simpa [monomial] using monomial_mean p (∅ : Finset E)

/-- The probability-generating function for the number of completely sampled
blocks. Distinct blocks in this one test share no host edge. Blocks in
different tests may overlap arbitrarily. -/
theorem block_generating_function [DecidableEq I] (p z : ℝ) (s : Finset I)
    (block : I → Finset E) (k : ℕ) (disj : (s : Set I).PairwiseDisjoint block)
    (size : ∀ i ∈ s, (block i).card = k) :
    (∑ ω, mass p ω * z^((s.filter (fun i => block i ⊆ selected ω)).card)) =
      ((z-1)*p^k+1)^s.card := by
  classical
  have expansion (ω : E → Bool) :
      z^((s.filter (fun i => block i ⊆ selected ω)).card) =
        ∑ t ∈ s.powerset, (z-1)^t.card * monomial ω (t.biUnion block) := by
    have terms (i : I) : (if block i ⊆ selected ω then z else 1) =
        (z-1)*monomial ω (block i)+1 := by
      rw [monomial_iff]
      split_ifs <;> ring
    calc
      _ = ∏ i ∈ s, (if block i ⊆ selected ω then z else 1) := by rw [← prod_filter]; simp
      _ = ∏ i ∈ s, ((z-1)*monomial ω (block i)+1) := prod_congr rfl (fun i _ => terms i)
      _ = _ := by
        rw [prod_add_one]
        apply sum_congr rfl
        intro t ht
        have dt : (t : Set I).PairwiseDisjoint block :=
          fun _ hi _ hj h => disj (mem_powerset.mp ht hi) (mem_powerset.mp ht hj) h
        simp only [prod_mul_distrib, prod_const]
        rw [monomial, prod_biUnion dt]
        rfl
  simp_rw [expansion, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ t ∈ s.powerset, (z-1)^t.card * p^(t.biUnion block).card := by
      apply sum_congr rfl
      intro t _
      rw [← monomial_mean p, mul_sum]
      apply sum_congr rfl
      intros
      ring
    _ = ∑ t ∈ s.powerset, (∏ _i ∈ t, (z-1)*p^k) := by
      apply sum_congr rfl
      intro t ht
      have sub := mem_powerset.mp ht
      have dt : (t : Set I).PairwiseDisjoint block := fun _ hi _ hj h => disj (sub hi) (sub hj) h
      have card : (t.biUnion block).card = t.card*k := by
        rw [card_biUnion dt]
        simp only [sum_congr rfl (fun i hi => size i (sub hi)), sum_const, smul_eq_mul]
      rw [card, Nat.mul_comm t.card k, pow_mul]
      simp [mul_pow]
    _ = _ := by rw [← prod_add_one]; simp

/-- A shifted exponential moment of the count of completely selected blocks. -/
private theorem block_exponential [DecidableEq I] (p θ offset : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (s : Finset I) (block : I → Finset E) (k : ℕ) (disj : (s : Set I).PairwiseDisjoint block)
    (size : ∀ i ∈ s, (block i).card = k) :
    (∑ ω, mass p ω * Real.exp (θ * ((s.filter (fun i => block i ⊆ selected ω)).card : ℝ)+offset)) ≤
      Real.exp ((s.card : ℝ)*((Real.exp θ-1)*p^k)+offset) := by
  classical
  have power : p^k ≤ 1 := pow_le_one₀ hp hp'
  have base : 0 ≤ (Real.exp θ-1)*p^k+1 := by
    nlinarith only [power,mul_nonneg (Real.exp_pos θ).le (pow_nonneg hp k)]
  have factor (n : ℕ) : Real.exp (θ*(n:ℝ)+offset) = (Real.exp θ)^n * Real.exp offset := by
    rw [Real.exp_add, mul_comm θ, Real.exp_nat_mul]
  simp_rw [factor, ← mul_assoc, ← sum_mul, block_generating_function p (Real.exp θ) s block k disj size]
  rw [Real.exp_add, mul_assoc (s.card : ℝ), Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ base (Real.add_one_le_exp _) _) (Real.exp_pos _).le

/-- The degree test has expectation at most `exp(-3pm/8)` when the full
degree is at most `2m` and the unacceptable threshold is `4pm`. -/
private theorem degree_moment (p m : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (S : Finset E) (size : (S.card : ℝ) ≤ 2*m) :
    (∑ ω, mass p ω * Real.exp ((1/4 : ℝ) * ((S.filter (fun e => e ∈ selected ω)).card : ℝ) - p*m)) ≤
      Real.exp (-(3*p*m/8)) := by
  classical
  have disj : (S : Set E).PairwiseDisjoint (fun e : E => ({e} : Finset E)) := by
    intro a _ b _ ne
    simpa using ne
  have moment := block_exponential p (1/4) (-(p*m)) hp hp' S
    (fun e => ({e} : Finset E)) 1 disj (fun _ _ => card_singleton _)
  simp only [singleton_subset_iff, pow_one, ← sub_eq_add_neg] at moment
  apply moment.trans
  apply Real.exp_le_exp.mpr
  have coef : Real.exp (1/4) - 1 ≤ 5/16 := by
    have t := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := 1/4) (by norm_num))).2
    nlinarith
  calc
    _ ≤ (S.card : ℝ)*((5/16)*p) - p*m := by gcongr
    _ ≤ (2*m)*((5/16)*p) - p*m := by gcongr
    _ = _ := by ring

/-- In a link each two-edge block is completely sampled with probability
`p²`. The lower test is exponentially small at half the guaranteed mean. -/
private theorem link_moment [DecidableEq I] (p n : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (T : Finset I) (block : I → Finset E) (many : n ≤ T.card)
    (disj : (T : Set I).PairwiseDisjoint block) (size : ∀ i ∈ T, (block i).card = 2) :
    (∑ ω, mass p ω * Real.exp ((-1/4 : ℝ)*((T.filter (fun i => block i ⊆ selected ω)).card : ℝ)
      +p^2*n/8)) ≤ Real.exp (-(p^2*n/16)) := by
  classical
  apply (block_exponential p (-1/4) (p^2*n/8) hp hp' T block 2 disj size).trans
  apply Real.exp_le_exp.mpr
  have coef : Real.exp (-1/4)-1 ≤ -3/16 := by
    have t := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := -1/4) (by norm_num))).2
    nlinarith
  calc
    _ ≤ (T.card : ℝ)*((-3/16)*p^2)+p^2*n/8 := by gcongr
    _ ≤ n*((-3/16)*p^2)+p^2*n/8 := by
      exact add_le_add (mul_le_mul_of_nonpos_right many (by nlinarith [sq_nonneg p])) le_rfl
    _ = _ := by ring

/-- Simultaneous preliminary reserve. The `star` sets are the host incidence
sets. Each target has at least `n` possible third vertices, with two distinct
host edges per choice and disjoint edge pairs at distinct choices. -/
theorem choose_reserve {V T : Type*} [Fintype V] [DecidableEq I]
    (targets : Finset T) (star : V → Finset E) (tips : T → Finset I) (link : T → I → Finset E)
    (p m n : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (degree : ∀ v, ((star v).card : ℝ) ≤ 2*m)
    (many : ∀ a ∈ targets, n ≤ (tips a).card)
    (disj : ∀ a ∈ targets, (tips a : Set I).PairwiseDisjoint (link a))
    (pair : ∀ a ∈ targets, ∀ i ∈ tips a, (link a i).card = 2)
    (budget : (Fintype.card V : ℝ)*Real.exp (-(3*p*m/8)) +
      targets.card*Real.exp (-(p^2*n/16)) < 1) :
    ∃ D : Finset E, (∀ v, (((star v).filter (fun e => e ∈ D)).card : ℝ) ≤ 4*p*m) ∧
      ∀ a ∈ targets, p^2*n/2 ≤ (((tips a).filter (fun i => link a i ⊆ D)).card : ℝ) := by
  classical
  let U (ω : E → Bool) (v : V) := Real.exp ((1/4 : ℝ)*
    (((star v).filter (fun e => e ∈ selected ω)).card : ℝ)-p*m)
  let L (ω : E → Bool) (a : T) := Real.exp ((-1/4 : ℝ)*
    (((tips a).filter (fun i => link a i ⊆ selected ω)).card : ℝ)+p^2*n/8)
  let loss (ω : E → Bool) := (∑ v, U ω v) + ∑ a ∈ targets, L ω a
  have avg : (∑ ω, mass p ω * loss ω) < 1 := by
    apply lt_of_le_of_lt _ budget
    simp only [loss, mul_add, mul_sum, sum_add_distrib]
    rw [sum_comm (s := univ (α := E → Bool)) (t := univ (α := V)),
      sum_comm (s := univ (α := E → Bool)) (t := targets)]
    apply add_le_add
    · simpa [U] using sum_le_sum (s := univ) (fun v _ => degree_moment p m hp hp' (star v) (degree v))
    · simpa [L] using sum_le_sum (s := targets) (fun a ha =>
        link_moment p n hp hp' (tips a) (link a) (many a ha) (disj a ha) (pair a ha))
  have good : ∃ ω, loss ω < 1 := by
    by_contra! h
    have contradiction : (∑ ω : E → Bool, mass p ω) ≤ ∑ ω, mass p ω * loss ω := by
      exact sum_le_sum (fun ω _ => by simpa using mul_le_mul_of_nonneg_left (h ω) (mass_nonneg p hp hp' ω))
    rw [total_mass] at contradiction
    exact (not_lt_of_ge contradiction) avg
  obtain ⟨ω,hω⟩ := good
  have Upos (v) : 0 ≤ U ω v := (Real.exp_pos _).le
  have Lpos (a) : 0 ≤ L ω a := (Real.exp_pos _).le
  refine ⟨selected ω, ?_, ?_⟩
  · intro v
    have h : U ω v < 1 := ((single_le_sum (fun i _ => Upos i) (mem_univ v)).trans
      (le_add_of_nonneg_right (sum_nonneg (fun i _ => Lpos i)))).trans_lt hω
    have small := Real.exp_lt_one_iff.mp h
    linarith
  · intro a ha
    have h : L ω a < 1 := ((single_le_sum (fun i _ => Lpos i) ha).trans
      (le_add_of_nonneg_left (sum_nonneg (fun i _ => Upos i)))).trans_lt hω
    have small := Real.exp_lt_one_iff.mp h
    linarith

/-- A sufficient order for the exponential union bound. The density
condition holds for `p = m ^ (-α)` when `0 ≤ α ≤ 1/4`. -/
theorem numerical_budget (m p b : ℝ) (hm : 1 ≤ m) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 1) (density : 1 ≤ p^4*m) (large : 8 < (b/96)^6*m) :
    (4*m)*Real.exp (-(3*p*m/8)) + (4*m^2)*Real.exp (-(p^2*(b*m)/16)) < 1 := by
  have hm' : 0 < m := by linarith
  let x := p^2*(b*m)/16
  have xpos : 0 ≤ x := by dsimp [x]; positivity
  have xle : x ≤ 3*p*m/8 := by
    have hp2 : p^2 ≤ p := by nlinarith only [mul_nonneg hp (sub_nonneg.mpr hp')]
    have step := mul_le_mul hp2 hb' hb.le hp
    have fact := mul_le_mul_of_nonneg_right step hm'.le
    dsimp [x]
    nlinarith only [fact, mul_nonneg hp hm'.le]
  have power : m^3 ≤ (p^2*m)^6 := by
    have sq : m ≤ (p^2*m)^2 := by nlinarith only [mul_le_mul_of_nonneg_right density hm'.le]
    have cube := pow_le_pow_left₀ hm'.le sq 3
    nlinarith only [cube]
  have many : 4*m + 4*m^2 < Real.exp x := by
    calc
      _ ≤ 8*m^2 := by nlinarith only [mul_nonneg hm'.le (sub_nonneg.mpr hm)]
      _ < ((b/96)^6*m)*m^2 := mul_lt_mul_of_pos_right large (by positivity)
      _ = (b/96)^6*m^3 := by ring
      _ ≤ (b/96)^6*(p^2*m)^6 := mul_le_mul_of_nonneg_left power (by positivity)
      _ = (x/6)^6 := by dsimp [x]; ring
      _ ≤ (Real.exp (x/6))^6 := pow_le_pow_left₀ (by positivity)
        (by linarith only [Real.add_one_le_exp (x/6)]) 6
      _ = Real.exp x := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc
    _ ≤ (4*m)*Real.exp (-x) + (4*m^2)*Real.exp (-x) :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg xle)) (by positivity)) le_rfl
    _ = (4*m+4*m^2)*Real.exp (-x) := by ring
    _ < Real.exp x*Real.exp (-x) := mul_lt_mul_of_pos_right many (Real.exp_pos _)
    _ = 1 := by rw [← Real.exp_add]; simp

/-- For actual host edges, the two sides arising from distinct third vertices
are disjoint. An individual pair contains exactly two edges. -/
private theorem link_structure {V : Type*} [DecidableEq V] (e : Sym2 V) (simple : ¬e.IsDiag)
    (T : Finset V) (outside : ∀ z ∈ T, z ∉ e.toFinset) :
    (T : Set V).PairwiseDisjoint (fun z => Reserve.sides Sym2.toFinset e z) ∧
    ∀ z ∈ T, (Reserve.sides Sym2.toFinset e z).card = 2 := by
  constructor
  · intro z hz w _ ne
    apply disjoint_left.mpr
    intro f hf hg
    obtain ⟨u,hu,he⟩ := mem_image.mp hf
    obtain ⟨v,hv,he'⟩ := mem_image.mp hg
    rcases Sym2.eq_iff.mp (he.trans he'.symm) with same | swapped
    · exact ne same.2
    · exact outside z hz (swapped.2 ▸ hv)
  · intro z _
    have inj : Function.Injective (fun x : V => s(x,z)) := by
      intro x y h
      rcases Sym2.eq_iff.mp h with same | swapped
      · exact same.1
      · exact swapped.1.trans swapped.2
    rw [Reserve.sides, card_image_of_injective _ inj, Sym2.card_toFinset_of_not_isDiag _ simple]

/-- Step 1 for a finite simple host graph. The reserve is an actual subset of
its unordered edges. A surviving third vertex has both of its triangle sides
in the reserve. The permitted third vertices may encode palette conditions. -/
theorem graph_reserve {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (tips : Sym2 V → Finset V) (p m b : ℝ)
    (hm : 1 ≤ m) (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (density : 1 ≤ p^4*m) (large : 8 < (b/96)^6*m)
    (order : (Fintype.card V : ℝ) ≤ 4*m) (deg : ∀ v, (G.degree v : ℝ) ≤ 2*m)
    (many : ∀ e ∈ G.edgeFinset, b*m ≤ (tips e).card)
    (legal : ∀ e ∈ G.edgeFinset, ∀ z ∈ tips e, z ∉ e.toFinset ∧
      Reserve.sides Sym2.toFinset e z ⊆ G.edgeFinset) :
    ∃ D : Finset (Sym2 V), D ⊆ G.edgeFinset ∧
      (∀ v, ((D.filter (fun e => v ∈ e)).card : ℝ) ≤ 4*p*m) ∧
      ∀ e ∈ G.edgeFinset, p^2*(b*m)/2 ≤
        (((tips e).filter (fun z => Reserve.sides Sym2.toFinset e z ⊆ D)).card : ℝ) := by
  classical
  have total : (∑ v, (G.degree v : ℝ)) = 2*(G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have edges : (G.edgeFinset.card : ℝ) ≤ 4*m^2 := by
    have sum : (∑ v, (G.degree v : ℝ)) ≤ (Fintype.card V : ℝ)*(2*m) := by
      simpa using sum_le_sum (s := univ) (fun v _ => deg v)
    nlinarith only [total, sum, mul_le_mul_of_nonneg_right order (show 0 ≤ 2*m by linarith)]
  have spec (e : Sym2 V) (he : e ∈ G.edgeFinset) := link_structure e
    (G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he)) (tips e)
    (fun z hz => (legal e he z hz).1)
  obtain ⟨S,hS,hlink⟩ := choose_reserve G.edgeFinset (fun v => G.incidenceFinset v) tips
    (fun e z => Reserve.sides Sym2.toFinset e z) p m (b*m) hp hp'
    (fun v => by rw [G.card_incidenceFinset_eq_degree]; exact deg v) many
    (fun e he => (spec e he).1) (fun e he => (spec e he).2)
    (lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right order (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_right edges (Real.exp_pos _).le))
      (numerical_budget m p b hm hp hp' hb hb' density large))
  refine ⟨S ∩ G.edgeFinset, inter_subset_right, ?_, ?_⟩
  · intro v
    have eq : (S ∩ G.edgeFinset).filter (fun e => v ∈ e) =
        (G.incidenceFinset v).filter (fun e => e ∈ S) := by
      ext e
      simp [G.incidenceFinset_eq_filter, and_comm, and_left_comm]
    rw [eq]
    exact hS v
  · intro e he
    have eq : (tips e).filter (fun z => Reserve.sides Sym2.toFinset e z ⊆ S ∩ G.edgeFinset) =
        (tips e).filter (fun z => Reserve.sides Sym2.toFinset e z ⊆ S) := by
      apply filter_congr
      intro z hz
      constructor
      · exact fun h => h.trans inter_subset_left
      · exact fun h => subset_inter h (legal e he z hz).2
    rw [eq]
    exact hlink e he

/-- The manuscript's density gives the elementary order estimate used in the
union bound. -/
theorem power_density (m α : ℝ) (hm : 1 ≤ m) (ha : 0 ≤ α) (ha' : α ≤ 1/4) :
    0 ≤ m^(-α) ∧ m^(-α) ≤ 1 ∧ 1 ≤ (m^(-α))^4*m := by
  have hm' : 0 < m := by linarith
  refine ⟨Real.rpow_nonneg hm'.le _, Real.rpow_le_one_of_one_le_of_nonpos hm (neg_nonpos.mpr ha),?_⟩
  calc
    1 ≤ m^((-α)*4+1) := Real.one_le_rpow hm (by linarith)
    _ = (m^(-α))^4*m := by
      rw [Real.rpow_add hm', Real.rpow_mul hm'.le, Real.rpow_one]
      norm_num

universe u

/-- Uniform form of the preliminary random reserve in Section 5. One order
threshold works for all finite hosts and systems of allowed triangles with
the indicated constants. Sampling density is exactly `p=m^(-α)`. -/
theorem preliminary_reserve (b α : ℝ) (hb : 0 < b) (hb' : b ≤ 1)
    (ha : 0 ≤ α) (ha' : α ≤ 1/4) :
    ∃ m₀ : ℕ, ∀ (m : ℕ), m₀ ≤ m →
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (tips : Sym2 V → Finset V),
      (Fintype.card V : ℝ) ≤ 4*m → (∀ v, (G.degree v : ℝ) ≤ 2*m) →
      (∀ e ∈ G.edgeFinset, b*m ≤ (tips e).card) →
      (∀ e ∈ G.edgeFinset, ∀ z ∈ tips e, z ∉ e.toFinset ∧
        Reserve.sides Sym2.toFinset e z ⊆ G.edgeFinset) →
      let p := (m : ℝ)^(-α)
      ∃ D : Finset (Sym2 V), D ⊆ G.edgeFinset ∧
        (∀ v, ((D.filter (fun e => v ∈ e)).card : ℝ) ≤ 4*p*m) ∧
        ∀ e ∈ G.edgeFinset, p^2*(b*m)/2 ≤
          (((tips e).filter (fun z => Reserve.sides Sym2.toFinset e z ⊆ D)).card : ℝ) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max 1 (8/(b/96)^6))
  refine ⟨M,?_⟩
  intro m hm V _ _ G _ tips order deg many legal p
  have bound := hM.trans_le (show (M:ℝ) ≤ m by exact_mod_cast hm)
  have enough : 1 ≤ (m:ℝ) := (le_max_left _ _).trans bound.le
  have large : 8 < (b/96)^6*(m:ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp ((le_max_right _ _).trans_lt bound)
  obtain ⟨positive,one,sparse⟩ := power_density m α enough ha ha'
  exact graph_reserve G tips p m b enough positive one hb hb' sparse large order deg many legal

end Overfull.RandomReserve
