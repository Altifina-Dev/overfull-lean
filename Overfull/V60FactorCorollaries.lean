import Overfull.V60Main
import Overfull.CriticalTwoFactor
import Overfull.SharpOrders
import Overfull.SharpRegular

/-! The factor corollaries in the introduction and the sharp degree cutoffs
at the end of Section 6. -/

namespace Overfull

open scoped Classical

/-- Corollary 1.2, with the paper's condition on all vertex sets. -/
theorem v60_one_factorization :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (d : ℕ), G.IsRegularOfDegree d → 2 * ((n - 1) / 8) ≤ d →
      NoOverfull G d → OneFactorization G d := by
  obtain ⟨n₀, pos, fac⟩ := regular_quarter_of_general v60_general
  exact ⟨n₀, pos, fun n hn G _ d reg bound clean =>
    fac n hn G d reg bound (fun S _ => clean S)⟩

/-- The paper's proper-subgraph definition of criticality is equivalent to
edge minimality on the full, nonisolated vertex set. -/
theorem v60_critical_iff_edge_minimal {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : CriticalDischarging.Critical G ↔
      EdgeMinimal G G.maxDegree ∧ ∀ v, ∃ w, G.Adj v w := by
  classical
  constructor
  · intro h
    refine ⟨⟨CaoChen.no_coloring G h, ?_⟩, CaoChen.has_neighbor G h⟩
    intro K sub
    let J : G.Subgraph := {
      verts := Set.univ
      Adj := K.Adj
      adj_sub := fun e => sub.le e
      edge_vert := fun _ => Set.mem_univ _
      symm := K.symm }
    have strict : J < ⊤ := lt_top_iff_ne_top.mpr (fun eq => sub.ne (by
      apply SimpleGraph.ext
      exact congrArg SimpleGraph.Subgraph.Adj eq))
    have inc : K.Copy J.coe := (J.spanningCoeEquivCoeOfSpanning (fun _ => Set.mem_univ _)).toCopy
    exact (h.2 J strict).of_hom inc.toLineGraphEmbedding.toHom
  · rintro ⟨minimal, neigh⟩
    exact ⟨minimal.chromaticIndex, minimal.colorable_proper_subgraph neigh⟩

/-- Corollary 1.8. The two-factor through a specified edge is spanning. -/
theorem v60_two_factor :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2 * ((n - 1) / 8) ≤ G.maxDegree → CriticalDischarging.Critical G →
      (∀ x y, G.Adj x y → ∃ K : SimpleGraph (Fin n), K ≤ G ∧ K.Adj x y ∧
        K.IsRegularOfDegree 2) ∧ (∃ K : SimpleGraph (Fin n), K ≤ G ∧ K.IsRegularOfDegree 2) := by
  obtain ⟨n₀, pos, two⟩ := CriticalTwoFactor.two_factor_of_general v60_general
  refine ⟨n₀, pos, ?_⟩
  intro n hn G _ bound critical
  obtain ⟨minimal, neigh⟩ := (v60_critical_iff_edge_minimal G).mp critical
  have through := two n hn G bound minimal neigh
  let x : Fin n := ⟨0, by omega⟩
  obtain ⟨y, xy⟩ := neigh x
  obtain ⟨K, sub, _, reg⟩ := through x y xy
  exact ⟨through, K, sub, reg⟩

theorem v60_general_order_bound (n d : ℕ) :
    2 * ((n - 1) / 8) ≤ d ↔ n ≤ if Even d then 4 * d + 8 else 4 * d + 4 := by
  split <;> rename_i hd <;> rw [Nat.even_iff] at hd <;> omega

theorem v60_regular_even_order_bound (n d : ℕ) (hn : Even n) :
    2 * (n / 10) ≤ d ↔ n ≤ if Even d then 5 * d + 8 else 5 * d + 3 := by
  rw [Nat.even_iff] at hn
  split <;> rename_i hd <;> rw [Nat.even_iff] at hd <;> omega

/-- The exact least sufficient degree threshold, separately at each large order. -/
theorem v60_general_degree_cutoff :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ k : ℕ,
      (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], k ≤ G.maxDegree →
        (G.lineGraph.chromaticNumber = G.maxDegree ↔ NoOverfull G G.maxDegree)) ↔
      2 * ((n - 1) / 8) ≤ k := by
  classical
  obtain ⟨n₀, _, characterize⟩ := v60_general
  refine ⟨max n₀ 33, by omega, ?_⟩
  intro n hn k
  constructor
  · intro all
    by_contra hk
    let d := 2 * ((n - 1) / 8) - 1
    obtain ⟨G, _, deg, index, oddClean⟩ := v60_sharp_each_order n (by omega)
    change G.maxDegree = d at deg
    change G.lineGraph.chromaticNumber = (d + 1 : ℕ) at index
    change NoOddOverfull G d at oddClean
    have kd : k ≤ G.maxDegree := by dsimp [d] at deg; omega
    have clean := (noOverfull_iff_noOddOverfull G d deg.le).mpr oddClean
    rw [← deg] at clean
    have same := (all G kd).mpr clean
    rw [deg, index] at same
    exact_mod_cast (show (d + 1 : ℕ) ≠ d by omega) (by exact_mod_cast same)
  · intro hk G _ hg
    exact characterize n (by omega) G (hk.trans hg)

/-- For each degree, a regular counterexample at the first even order
outside its parity-dependent bound. -/
theorem v60_regular_first_excluded (d : ℕ) (hd : 3 ≤ d) :
    let n := if Even d then 5 * d + 10 else 5 * d + 5
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.IsRegularOfDegree d ∧
      G.lineGraph.chromaticNumber = (d + 1 : ℕ) ∧ NoOverfull G d ∧ ¬ OneFactorization G d := by
  classical
  obtain ⟨G, con, reg, index, clean⟩ := v60_sharp_regular d hd
  have : NeZero (if Even d then 5 * d + 10 else 5 * d + 5) := ⟨by split <;> omega⟩
  have deg := reg.maxDegree_eq
  refine ⟨G, con, reg, index, (noOverfull_iff_noOddOverfull G _ deg.le).mpr clean, ?_⟩
  intro fac
  have colored := (oneFactorization_iff_colorable_of_regular G reg).mp fac
  have high := colored.chromaticNumber_le
  rw [index] at high
  exact_mod_cast (show ¬ d + 1 ≤ d by omega) (by exact_mod_cast high)

/-- The infinite regular sequence at one below the degree cutoff. -/
theorem v60_regular_sharp_sequence (r : ℕ) (hr : 1 ≤ r) :
    let n := 10 * r + 10
    let d := 2 * r + 1
    d = 2 * (n / 10) - 1 ∧ ∃ G : SimpleGraph (Fin n),
      G.Connected ∧ G.IsRegularOfDegree d ∧ NoOverfull G d ∧ ¬ OneFactorization G d := by
  refine ⟨by omega, ?_⟩
  have h := v60_regular_first_excluded (2 * r + 1) (by omega)
  have odd : ¬ Even (2 * r + 1) := by rw [Nat.even_iff]; omega
  have order : 5 * (2 * r + 1) + 5 = 10 * r + 10 := by omega
  rw [ite_eq_right odd, order] at h
  obtain ⟨G, con, reg, _, clean, obstruction⟩ := h
  exact ⟨G, con, reg, clean, obstruction⟩

private theorem small_shore_cut {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree d) (S : Finset (Fin n)) (pos : 0 < S.card) (hs : S.card ≤ d) :
    (d : ℤ) ≤ Cuts.cutSize (graphEdgeEnds G) S := by
  classical
  let H := G.induce (S : Set (Fin n))
  have sum := H.sum_degrees_eq_twice_card_edges
  have degrees : ∑ v, H.degree v ≤ S.card * (S.card - 1) := calc
    _ ≤ ∑ _v : S, (S.card - 1) := Finset.sum_le_sum (fun v _ => by
      have h := H.degree_lt_card_verts v
      have size : Fintype.card (↑(S : Set (Fin n))) = S.card := Fintype.card_coe S
      rw [size] at h
      omega)
    _ = _ := by simp
  have edges : inducedEdgeCount G S = H.edgeFinset.card := by
    rw [inducedEdgeCount, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  rw [sum, ← edges] at degrees
  have bound : (2 : ℤ) * inducedEdgeCount G S ≤ (S.card : ℤ) * ((S.card : ℤ) - 1) := by
    have h : (2 : ℤ) * inducedEdgeCount G S ≤ (S.card : ℤ) * ((S.card - 1 : ℕ) : ℤ) := by
      exact_mod_cast degrees
    simpa only [Nat.cast_sub (show 1 ≤ S.card by omega), Nat.cast_one] using h
  rw [Cuts.regular_cut _ _ (d : ℤ) (fun v _ => by rw [graphEdgeEnds_degree, reg v]),
    graphEdgeEnds_internal]
  have spos : (1 : ℤ) ≤ S.card := by exact_mod_cast (show 1 ≤ S.card by omega)
  have ds : (S.card : ℤ) ≤ d := by exact_mod_cast hs
  nlinarith only [bound, mul_nonneg (sub_nonneg.mpr spos) (sub_nonneg.mpr ds)]

/-- The odd-cut observation preceding Corollary 1.2. -/
theorem v60_even_regular_no_odd_overfull {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (reg : G.IsRegularOfDegree d) (even : Even n)
    (dense : 2 * ((n + 3) / 4) - 1 ≤ d) : NoOddOverfull G d := by
  classical
  intro S odd
  rw [Nat.odd_iff] at odd
  rw [Nat.even_iff] at even
  have compl : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  have total : S.card ≤ n := by simpa using S.card_le_univ
  have cut : (d : ℤ) ≤ Cuts.cutSize (graphEdgeEnds G) S := by
    by_cases smaller : S.card ≤ Sᶜ.card
    · exact small_shore_cut G reg S (by omega) (by omega)
    · have h := small_shore_cut G reg Sᶜ (by omega) (by omega)
      have same : graphCutEdges G Sᶜ = graphCutEdges G S := by
        simp only [graphCutEdges, compl_compl, and_comm]
      rwa [graphEdgeEnds_cutSize, same, ← graphEdgeEnds_cutSize] at h
  have h := Cuts.odd_overfull_iff (graphEdgeEnds G) S (d : ℤ) odd
    (fun v _ => by rw [graphEdgeEnds_degree, reg v])
  rw [graphEdgeEnds_internal] at h
  exact_mod_cast (le_of_not_gt (fun big => (not_lt_of_ge cut) (h.mp big)))

/-- The sufficiently large even-order 1-factorization consequence at
degree at least twice the ceiling of one quarter of the order minus one. -/
theorem v60_even_one_factorization :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (d : ℕ), G.IsRegularOfDegree d → Even n → 2 * ((n + 3) / 4) - 1 ≤ d →
      OneFactorization G d := by
  obtain ⟨n₀, pos, fac⟩ := regular_quarter_of_general v60_general
  refine ⟨n₀, pos, ?_⟩
  intro n hn G _ d reg even bound
  exact fac n hn G d reg (by omega) (v60_even_regular_no_odd_overfull G reg even bound)

end Overfull
