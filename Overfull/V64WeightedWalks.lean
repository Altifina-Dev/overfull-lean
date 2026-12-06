import Overfull.ExpansionWalks
import Overfull.DoubleCover
import Overfull.V64WeightedRefinement

/-! Weighted degree and cut bounds in a surviving cell of the bipartite
double cover give many walks in its simple graph of heavy pairs (Lemma 3.1).
Weights are normalized by the multiplicity bound. -/

namespace Overfull.V64.WeightedWalks

open Finset
open scoped Classical

structure Weights (V : Type*) where
  val : V → V → ℝ
  symm : ∀ u v, val u v = val v u
  diagonal : ∀ v, val v v = 0
  nonneg : ∀ u v, 0 ≤ val u v
  atMostOne : ∀ u v, val u v ≤ 1

variable {V : Type*} [DecidableEq V] (w : Weights V)

def row (S : Finset V) (v : V) : ℝ := ∑ x ∈ S, w.val v x

def between (A B : Finset V) : ℝ := ∑ x ∈ A, row w B x

omit [DecidableEq V] in
private theorem between_comm (A B : Finset V) : between w A B = between w B A := by
  unfold between row
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => w.symm x y

/-- Weight of the crossing pairs in the bipartite cut at `U`. -/
def cut (A B U : Finset V) : ℝ :=
  between w (A ∩ U) (B \ U) + between w (B ∩ U) (A \ U)

def heavyGraph {ρ : ℝ} (hρ : 0 < ρ) : SimpleGraph V where
  Adj x y := ρ ≤ w.val x y
  symm := ⟨fun x y h => (w.symm x y) ▸ h⟩
  loopless := ⟨fun x h => hρ.not_ge (by simpa only [w.diagonal] using h)⟩

/-- Weighted hypotheses on the two shores. The degree loss in the manuscript
is `loss = 2*η*N`. The last numerical bound makes a nearly full shore reach
the entire opposite shore. -/
structure CellBounds (A B : Finset V) (N d loss ρ γ : ℝ) : Prop where
  disjoint : Disjoint A B
  order_pos : 0 < N
  density_pos : 0 < ρ
  degree_pos : 0 < d
  degree_cap : d ≤ N
  loss_nonneg : 0 ≤ loss
  loss_small : loss ≤ ρ * N
  cut_margin : 8 * ρ < γ
  saturation : 2 * ρ * N ≤ d - loss - N / 40
  left_size : (A.card : ℝ) ≤ N
  right_size : (B.card : ℝ) ≤ N
  left_degree : ∀ x ∈ A, d - loss ≤ row w B x ∧ row w B x ≤ d
  right_degree : ∀ y ∈ B, d - loss ≤ row w A y ∧ row w A y ≤ d
  large_cut : ∀ U ⊆ A ∪ B, N / 40 ≤ (U.card : ℝ) →
    N / 40 ≤ ((A ∪ B) \ U).card → γ * N ^ 2 ≤ cut w A B U

variable {A B S : Finset V} {N d loss ρ γ : ℝ}

theorem CellBounds.swap (C : CellBounds w A B N d loss ρ γ) : CellBounds w B A N d loss ρ γ := by
  refine ⟨C.disjoint.symm, C.order_pos, C.density_pos, C.degree_pos, C.degree_cap,
    C.loss_nonneg, C.loss_small, C.cut_margin, C.saturation, C.right_size, C.left_size,
    C.right_degree, C.left_degree, ?_⟩
  intro U sub s t
  rw [union_comm B A] at sub t
  simpa only [cut, add_comm] using C.large_cut U sub s t

omit [DecidableEq V] in
private theorem row_le_heavy {S : Finset V} (hρ : 0 < ρ) (hS : (S.card : ℝ) ≤ N) (y : V) :
    row w S y ≤ (Expansion.into (heavyGraph w hρ) S y : ℝ) + ρ * N := by
  have point (x : V) : w.val y x ≤ (if ρ ≤ w.val y x then (1 : ℝ) else 0) + ρ := by
    split
    · linarith [w.atMostOne y x]
    · linarith
  have sumBound := sum_le_sum (s := S) (fun x _ => point x)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at sumBound
  change row w S y ≤ ((S.filter (fun x => ρ ≤ w.val y x)).card : ℝ) + ρ * N
  rw [natCast_card_filter]
  exact sumBound.trans (by nlinarith only [mul_le_mul_of_nonneg_right hS hρ.le])

private theorem cut_at_neighborhood {T : Finset V} (hAB : Disjoint A B)
    (hS : S ⊆ A) (hT : T ⊆ B) :
    cut w A B (S ∪ T) = between w T A - between w S B + 2 * between w (B \ T) S := by
  have hz : ∀ v ∈ A, v ∉ B := disjoint_left.mp hAB
  have aIn : A ∩ (S ∪ T) = S := by ext v; grind
  have bIn : B ∩ (S ∪ T) = T := by ext v; grind
  have aOut : A \ (S ∪ T) = A \ S := by ext v; grind
  have bOut : B \ (S ∪ T) = B \ T := by ext v; grind
  rw [cut, aIn, bIn, aOut, bOut, between_comm w S (B \ T), between_comm w T (A \ S),
    between_comm w T A, between_comm w S B]
  have sp : between w (A \ S) T + between w S T = between w A T := sum_sdiff hS
  have sq : between w (B \ T) S + between w T S = between w B S := sum_sdiff hT
  linarith only [sp, sq, between_comm w S T]

/-- The robust neighborhood in the simple heavy graph grows by `ρ*N`.
The intermediate set `T` uses vertex-to-set weight at least `2*ρ*N`. -/
theorem heavy_neighbor_growth (C : CellBounds w A B N d loss ρ γ) (hS : S ⊆ A)
    (large : N / 40 ≤ (S.card : ℝ)) (outside : N / 40 ≤ ((A \ S).card : ℝ)) :
    (S.card : ℝ) + ρ * N ≤ (Expansion.robust (heavyGraph w C.density_pos) B S (ρ*N)).card := by
  let T := B.filter fun y => 2 * ρ * N ≤ row w S y
  have hT : T ⊆ B := filter_subset _ _
  have inc : A \ S ⊆ (A ∪ B) \ (S ∪ T) := by
    have dis := disjoint_left.mp C.disjoint
    intro x hx
    grind
  have bound := C.large_cut (S ∪ T) (union_subset_union hS hT)
    (large.trans (by exact_mod_cast card_le_card (subset_union_left (s₂ := T))))
    (outside.trans (by exact_mod_cast card_le_card inc))
  rw [cut_at_neighborhood w C.disjoint hS hT] at bound
  have upper : between w T A ≤ T.card * d := by
    calc
      _ ≤ ∑ _y ∈ T, d := sum_le_sum fun y hy => (C.right_degree y (hT hy)).2
      _ = _ := by simp
  have lower : S.card * (d - loss) ≤ between w S B := by
    calc
      _ = ∑ _x ∈ S, (d - loss) := by simp [mul_sub]
      _ ≤ _ := sum_le_sum fun x hx => (C.left_degree x (hS hx)).1
  have escape : between w (B \ T) S ≤ N * (2 * ρ * N) := by
    calc
      _ ≤ ∑ _y ∈ B \ T, (2 * ρ * N) := by
        apply sum_le_sum
        intro y hy
        obtain ⟨inB, outT⟩ := mem_sdiff.mp hy
        exact (lt_of_not_ge (fun h => outT (mem_filter.mpr ⟨inB, h⟩))).le
      _ = ((B \ T).card : ℝ) * (2 * ρ * N) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((show ((B \ T).card : ℝ) ≤ B.card by exact_mod_cast card_le_card sdiff_subset).trans
          C.right_size) (by nlinarith only [mul_pos C.density_pos C.order_pos])
  have sizeS : (S.card : ℝ) ≤ N :=
    (show (S.card : ℝ) ≤ A.card by exact_mod_cast card_le_card hS).trans C.left_size
  have gain : 3 * ρ * N ^ 2 < d * ((T.card : ℝ) - S.card) := by
    nlinarith only [bound, upper, lower, escape,
      mul_le_mul_of_nonneg_right sizeS C.loss_nonneg,
      mul_le_mul_of_nonneg_right C.loss_small C.order_pos.le,
      mul_lt_mul_of_pos_right C.cut_margin (sq_pos_of_pos C.order_pos)]
  have Tlarge : (S.card : ℝ) + ρ * N ≤ T.card := by
    by_contra! h
    have small : (T.card : ℝ) - S.card < ρ * N := by linarith
    nlinarith only [gain, mul_lt_mul_of_pos_left small C.degree_pos,
      mul_le_mul_of_nonneg_right C.degree_cap (mul_nonneg C.density_pos.le C.order_pos.le),
      mul_nonneg C.density_pos.le (sq_nonneg N)]
  apply Tlarge.trans
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro y hy
  obtain ⟨inB, weight⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨inB, by linarith [row_le_heavy w C.density_pos sizeS y]⟩

private theorem full_of_small_complement (C : CellBounds w A B N d loss ρ γ) (hS : S ⊆ A)
    (few : ((A \ S).card : ℝ) < N / 40) :
    Expansion.robust (heavyGraph w C.density_pos) B S (ρ*N) = B := by
  apply filter_eq_self.mpr
  intro y hy
  have split : row w (A \ S) y + row w S y = row w A y := sum_sdiff hS
  have missing : row w (A \ S) y ≤ ((A \ S).card : ℝ) := by
    calc
      _ ≤ ∑ _x ∈ A \ S, (1 : ℝ) := sum_le_sum fun x _ => w.atMostOne y x
      _ = _ := by simp
  have sizeS : (S.card : ℝ) ≤ N :=
    (show (S.card : ℝ) ≤ A.card by exact_mod_cast card_le_card hS).trans C.left_size
  linarith [C.saturation, (C.right_degree y hy).1, row_le_heavy w C.density_pos sizeS y]

private theorem neighborhood_step (C : CellBounds w A B N d loss ρ γ) :
    let G := heavyGraph w C.density_pos
    let a := ρ * N
    Expansion.robust G B A a = B ∧
      ∀ S ⊆ A, N/40 ≤ (S.card : ℝ) → Expansion.robust G B S a = B ∨
        S.card + a ≤ (Expansion.robust G B S a).card := by
  have positive := C.order_pos
  refine ⟨full_of_small_complement w C Subset.rfl (by simp; linarith), ?_⟩
  intro S sub large
  rcases lt_or_ge ((A \ S).card : ℝ) (N / 40) with few | many
  · exact Or.inl (full_of_small_complement w C sub few)
  · exact Or.inr (heavy_neighbor_growth w C sub large many)

/-- Every prescribed opposite-shore pair in a surviving cell has the
manuscript's common odd-length walk bound in the graph of heavy pairs.
With `ρ = 1/h` the hypothesis on the number of steps holds with equality. -/
theorem walks_of_weighted_cell [Fintype V] (C : CellBounds w A B N d loss ρ γ)
    {h : ℕ} (steps : 1 ≤ (h : ℝ) * ρ) {x z : V} (hx : x ∈ A) (hz : z ∈ B) :
    (ρ * N) ^ (2 * h) ≤
      (((heavyGraph w C.density_pos).finsetWalkLength (2 * h + 1) x z).card : ℝ) := by
  let G := heavyGraph w C.density_pos
  let a := ρ * N
  have ap : 0 < a := mul_pos C.density_pos C.order_pos
  have Np := C.order_pos
  have pq := neighborhood_step w C
  have qp := neighborhood_step w (C.swap w)
  let seed := A.filter (G.Adj z)
  let reached : ℕ → Finset V := Nat.rec seed (fun _ S => Expansion.robust G A (Expansion.robust G B S a) a)
  have next (i : ℕ) :
      reached (i + 1) = Expansion.robust G A (Expansion.robust G B (reached i) a) a := rfl
  have inA (i : ℕ) : reached i ⊆ A := by cases i <;> exact filter_subset _ _
  have seedSize : N / 40 < (seed.card : ℝ) := by
    have weight := row_le_heavy w C.density_pos C.left_size z
    change row w A z ≤ (seed.card : ℝ) + a at weight
    have sat : 2 * a ≤ d - loss - N/40 := by dsimp [a]; linarith [C.saturation]
    linarith [(C.right_degree z hz).1]
  have growth (i : ℕ) : reached i = A ∨
      (seed.card : ℝ) + 2 * (i : ℝ) * a ≤ (reached i).card := by
    induction i with
    | zero => exact Or.inr (by simp [reached])
    | succ i ih =>
      rcases ih with full | grow
      · exact Or.inl (by rw [next, full, pq.1, qp.1])
      · have large : N / 40 ≤ ((reached i).card : ℝ) := by
          nlinarith only [seedSize, grow, mul_nonneg (Nat.cast_nonneg i) ap.le]
        rcases pq.2 (reached i) (inA i) large with full | gain
        · exact Or.inl (by rw [next, full, qp.1])
        · let T := Expansion.robust G B (reached i) a
          change (reached i).card + a ≤ (T.card : ℝ) at gain
          have nextLarge : N / 40 ≤ (T.card : ℝ) := by linarith
          rcases qp.2 T (filter_subset _ _) nextLarge with full | gain'
          · exact Or.inl full
          · right
            change (T.card : ℝ) + a ≤ (reached (i + 1)).card at gain'
            push_cast
            nlinarith only [grow, gain, gain']
  have many (i : ℕ) (u : V) (hu : u ∈ reached i) :
      a ^ (2 * i) ≤ ((G.finsetWalkLength (2 * i + 1) u z).card : ℝ) := by
    induction i generalizing u with
    | zero =>
      have adj : G.Adj z u := (mem_filter.mp hu).2
      have pos : 0 < (G.finsetWalkLength 1 u z).card :=
        card_pos.mpr ⟨adj.symm.toWalk, SimpleGraph.mem_finsetWalkLength_iff.mpr adj.symm.length_toWalk⟩
      simpa using (show (1 : ℝ) ≤ (G.finsetWalkLength 1 u z).card by exact_mod_cast pos)
    | succ i ih =>
      have first (v : V) (hv : v ∈ Expansion.robust G B (reached i) a) :=
        Expansion.propagate G (pow_nonneg ap.le (2*i)) hv ih
      have second := Expansion.propagate G (mul_nonneg ap.le (pow_nonneg ap.le (2*i))) hu first
      rw [show 2*(i+1) = 2*i+1+1 by omega, pow_succ, pow_succ]
      convert second using 1
      ac_rfl
  have full : reached h = A := by
    rcases growth h with full | grow
    · exact full
    · have cap : ((reached h).card : ℝ) ≤ N :=
        (show ((reached h).card : ℝ) ≤ A.card by exact_mod_cast card_le_card (inA h)).trans C.left_size
      have time : N ≤ (h : ℝ) * a := by
        dsimp [a]
        nlinarith only [mul_le_mul_of_nonneg_right steps Np.le]
      exfalso
      linarith
  exact many h x (full.symm ▸ hx)

section Sheets

variable {E : Type*}

/-- Normalize every edge-bundle multiplicity by its common upper bound. -/
noncomputable def bundleWeights [Fintype E] (G : Multigraph V E) {r : ℕ}
    (hr : 0 < r) (cap : G.MultiplicityLE r) : Weights V where
  val u v := (G.multiplicity u v : ℝ) / r
  symm u v := by
    have eq : G.parallelEdges u v = G.parallelEdges v u := by
      ext e
      simp [Multigraph.parallelEdges, Multigraph.Joins, or_comm]
    rw [Multigraph.multiplicity, Multigraph.multiplicity, eq]
  diagonal v := by
    have eq : G.parallelEdges v v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have h := (mem_filter.mp he).2
      change G.ends e = (v,v) ∨ G.ends e = (v,v) at h
      exact G.loopless e (by rw [h.elim id id])
    simp [Multigraph.multiplicity, eq]
  nonneg u v := by positivity
  atMostOne u v := (div_le_one (by exact_mod_cast hr : (0 : ℝ) < r)).mpr (by exact_mod_cast cap u v)

/-- The surviving cell as a subtype of the bipartite double cover. -/
def sheetCellWeights (W : Finset (V × Bool)) : Weights W where
  val x y := if x.val.2 = y.val.2 then 0 else w.val x.val.1 y.val.1
  symm x y := by
    by_cases same : x.val.2 = y.val.2
    · simp [same]
    · simp [same, Ne.symm same, w.symm x.val.1 y.val.1]
  diagonal x := by simp
  nonneg x y := by split <;> first | exact le_rfl | exact w.nonneg _ _
  atMostOne x y := by split <;> first | exact zero_le_one | exact w.atMostOne _ _

omit [DecidableEq V] in
theorem sheetCellWeights_eq_multiplicity [Fintype E] (G : Multigraph V E) {r : ℕ}
    (hr : 0 < r) (cap : G.MultiplicityLE r) (W : Finset (V × Bool)) (x y : W) :
    (sheetCellWeights (bundleWeights G hr cap) W).val x y =
      (WeightedRefinement.sheetWeight G (x.val, y.val) : ℝ) / r := by
  by_cases same : x.val.2 = y.val.2 <;>
    simp [sheetCellWeights, bundleWeights, WeightedRefinement.sheetWeight, same]

omit [DecidableEq V] in
theorem sheet_heavy_graph (W : Finset (V × Bool)) (hρ : 0 < ρ) :
    heavyGraph (sheetCellWeights w W) hρ =
      (DoubleCover.cover (heavyGraph w hρ)).induce (↑W : Set (V × Bool)) := by
  ext x y
  change (ρ ≤ if x.val.2 = y.val.2 then 0 else w.val x.val.1 y.val.1) ↔
    ρ ≤ w.val x.val.1 y.val.1 ∧ x.val.2 ≠ y.val.2
  by_cases same : x.val.2 = y.val.2 <;> simp [same, hρ.not_ge]

private def shore (W : Finset (V × Bool)) (b : Bool) : Finset W := univ.filter fun x => x.val.2 = b

omit [DecidableEq V] in
private theorem mem_shore {W : Finset (V × Bool)} {b : Bool} (x : W) :
    x ∈ shore W b ↔ x.val.2 = b := by simp [shore]

omit [DecidableEq V] in
private theorem shore_size [Fintype V] (W : Finset (V × Bool)) (b : Bool) :
    (shore W b).card ≤ Fintype.card V := by
  let project (x : W) := x.val.1
  have inj : Set.InjOn project (↑(shore W b) : Set W) := by
    intro x hx y hy h
    exact Subtype.ext (Prod.ext h (((mem_shore x).mp hx).trans ((mem_shore y).mp hy).symm))
  simpa using card_le_card_of_injOn project (t := (univ : Finset V)) (fun _ _ => mem_univ _) inj

private theorem opposite_rows (W : Finset (V × Bool)) (b : Bool) (x : W) (hx : x.val.2 = b)
    (U : Finset W) :
    row (sheetCellWeights w W) (shore W (!b) \ U) x = row (sheetCellWeights w W) (univ \ U) x := by
  have eq : shore W (!b) \ U = (univ \ U).filter (fun y : W => y.val.2 = !b) := by
    ext y
    simp [shore, and_comm]
  rw [row, eq, sum_filter, row]
  apply sum_congr rfl
  intro y _
  by_cases same : y.val.2 = b
  · simp [hx, same, sheetCellWeights]
  · have other : y.val.2 = !b := by cases b <;> cases hs : y.val.2 <;> simp_all
    simp [other]

private theorem sheet_cut (W : Finset (V × Bool)) (b : Bool) (U : Finset W) :
    cut (sheetCellWeights w W) (shore W b) (shore W (!b)) U =
      between (sheetCellWeights w W) U (univ \ U) := by
  let P := shore W b
  let Q := shore W (!b)
  have rows (s : Bool) :
      between (sheetCellWeights w W) (shore W s ∩ U) (shore W (!s) \ U) =
        between (sheetCellWeights w W) (shore W s ∩ U) (univ \ U) :=
    sum_congr rfl fun x hx => opposite_rows w W s x ((mem_shore x).mp (mem_inter.mp hx).1) U
  have dis : Disjoint (P ∩ U) (Q ∩ U) := by
    apply disjoint_left.mpr
    intro x hx hy
    have l := (mem_shore x).mp (mem_inter.mp hx).1
    have r := (mem_shore x).mp (mem_inter.mp hy).1
    change x.val.2 = b at l
    change x.val.2 = !b at r
    cases b <;> simp_all
  have cover : (P ∩ U) ∪ (Q ∩ U) = U := by
    ext x
    simp only [P, Q, mem_union, mem_inter, mem_shore]
    cases x.val.2 <;> cases b <;> simp
  have other : between (sheetCellWeights w W) (Q ∩ U) (P \ U) =
      between (sheetCellWeights w W) (Q ∩ U) (univ \ U) := by simpa [P, Q] using rows (!b)
  rw [cut, rows b, other]
  change (∑ x ∈ P ∩ U, _) + (∑ x ∈ Q ∩ U, _) = ∑ x ∈ U, _
  rw [← sum_union dis, cover]

/-- Surviving-cell form of Lemma 3.1. The input cut is the total normalized
weight from `U` to its complement in the cell; degrees retain the same
normalization. The resulting walks stay in the induced surviving cell of the
double cover of the heavy-pair graph. -/
theorem walks_of_surviving_sheet_cell [Fintype V] (W : Finset (V × Bool))
    (hN : N = Fintype.card V) (Np : 0 < N) (ρp : 0 < ρ) (dp : 0 < d)
    (dcap : d ≤ N) (lp : 0 ≤ loss) (ls : loss ≤ ρ * N) (margin : 8 * ρ < γ)
    (saturate : 2 * ρ * N ≤ d - loss - N / 40)
    (degrees : ∀ x : W, d - loss ≤ row (sheetCellWeights w W) univ x ∧
      row (sheetCellWeights w W) univ x ≤ d)
    (cuts : ∀ U : Finset W, N / 40 ≤ (U.card : ℝ) → N / 40 ≤ ((univ \ U).card : ℝ) →
      γ * N ^ 2 ≤ between (sheetCellWeights w W) U (univ \ U))
    {h : ℕ} (steps : 1 ≤ (h : ℝ) * ρ) (x z : W) (opposite : x.val.2 ≠ z.val.2) :
    (ρ * N) ^ (2*h) ≤
      ((((DoubleCover.cover (heavyGraph w ρp)).induce (↑W : Set (V × Bool))).finsetWalkLength
        (2*h+1) x z).card : ℝ) := by
  let b := x.val.2
  have sep : Disjoint (shore W b) (shore W (!b)) := by
    apply disjoint_left.mpr
    intro u hu hv
    have l := (mem_shore u).mp hu
    have r := (mem_shore u).mp hv
    cases b <;> simp_all
  have sides : shore W b ∪ shore W (!b) = univ := by
    ext u
    simp only [mem_union, mem_shore, mem_univ, iff_true]
    cases b <;> cases u.val.2 <;> decide
  have size (s : Bool) : ((shore W s).card : ℝ) ≤ N := by
    rw [hN]
    exact_mod_cast shore_size W s
  have deg (s : Bool) (y : W) (hy : y ∈ shore W s) :
      d - loss ≤ row (sheetCellWeights w W) (shore W (!s)) y ∧
        row (sheetCellWeights w W) (shore W (!s)) y ≤ d := by
    have eq := opposite_rows w W s y ((mem_shore y).mp hy) ∅
    simp only [sdiff_empty] at eq
    rw [eq]
    exact degrees y
  have C : CellBounds (sheetCellWeights w W) (shore W b) (shore W (!b)) N d loss ρ γ := by
    refine ⟨sep, Np, ρp, dp, dcap, lp, ls, margin, saturate, size b, size (!b), deg b, ?_, ?_⟩
    · simpa only [Bool.not_not] using deg (!b)
    · intro U _ l r
      rw [sides] at r
      rw [sheet_cut]
      exact cuts U l r
  have zSide : z ∈ shore W (!b) := by
    apply (mem_shore z).mpr
    dsimp [b]
    cases h₁ : x.val.2 <;> cases h₂ : z.val.2 <;> simp_all
  have result := walks_of_weighted_cell (sheetCellWeights w W) C steps ((mem_shore x).mpr rfl) zSide
  rw [sheet_heavy_graph] at result
  apply result.trans_eq
  congr 4
  apply Subsingleton.elim

/-- Lemma 3.1 with the manuscript's parameter choices: the cut bound is
`δ*N²/16`, the degree loss is `2*η*N`, and the walk coefficient is
`ρ^(2*h)` for the common length `2*h+1`. -/
theorem partition_cell_walk_bound [Fintype V] (W : Finset (V × Bool))
    {δ η c : ℝ} {h : ℕ} (hN : N = Fintype.card V) (Np : 0 < N) (ρp : 0 < ρ)
    (dp : 0 < d) (dcap : d ≤ N) (hc : 0 < c) (order : N ≤ (6-c)*d)
    (δp : 0 < δ) (δsmall : δ ≤ 1) (height : 128/δ < (h : ℝ)) (scale : (h : ℝ)*ρ = 1)
    (ηp : 0 ≤ η) (ηsmall : η ≤ ρ/2)
    (degrees : ∀ x : W, d - 2*η*N ≤ row (sheetCellWeights w W) univ x ∧
      row (sheetCellWeights w W) univ x ≤ d)
    (cuts : ∀ U : Finset W, N / 40 ≤ (U.card : ℝ) → N / 40 ≤ ((univ \ U).card : ℝ) →
      (δ/16) * N ^ 2 ≤ between (sheetCellWeights w W) U (univ \ U))
    (x z : W) (opposite : x.val.2 ≠ z.val.2) :
    ρ ^ (2*h) * N ^ (2*h) ≤
      ((((DoubleCover.cover (heavyGraph w ρp)).induce (↑W : Set (V × Bool))).finsetWalkLength
        (2*h+1) x z).card : ℝ) := by
  have window : 128 * ρ < δ := by
    calc
      _ < ((h : ℝ) * δ) * ρ := mul_lt_mul_of_pos_right ((div_lt_iff₀ δp).mp height) ρp
      _ = δ := by rw [mul_right_comm, scale, one_mul]
  have degreeRoom : N ≤ 6*d := by nlinarith only [order, mul_nonneg hc.le dp.le]
  have small : ρ * N ≤ N/128 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show 128*ρ ≤ 1 from window.le.trans δsmall) Np.le]
  have lost : 2*η*N ≤ ρ*N := by
    nlinarith only [mul_le_mul_of_nonneg_right ηsmall Np.le]
  have many := walks_of_surviving_sheet_cell w W hN Np ρp dp dcap
    (show 0 ≤ 2*η*N by positivity) lost (show 8*ρ < δ/16 by linarith)
    (show 2*ρ*N ≤ d-2*η*N-N/40 by linarith) degrees cuts scale.ge x z opposite
  simpa only [mul_pow] using many

end Sheets

end Overfull.V64.WeightedWalks
