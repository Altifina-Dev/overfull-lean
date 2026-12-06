import Overfull.V64BisectionRepair
import Overfull.V64SplitBundles

/-! One division of the physical edge copies and the color lists of a
loopless multigraph, with the same uniform order threshold in both shapes. -/

namespace Overfull.V64.Marking

open Finset
open scoped Classical

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I]

def childSet {X : Type*} [Fintype X] [DecidableEq X] (b : Bool) (C : Finset X) : Finset X :=
  if b then C else Cᶜ

noncomputable def goodBundleGraph (G : Multigraph V E) (s : ℕ) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | goodCount s (G.bundle e).card}

/-- Every count is integral, so the two doubled inequalities express
distance at most one from half of the original multiplicity. -/
structure PaletteDivision (G : Multigraph V E) (P : V → Finset I) (S : CoreShape V)
    (s L : ℕ) (a : ℝ) (C : Finset I) (F : Finset E) : Prop where
  row : ∀ b x, (G.onEdges (childSet b F)).degree x = ((childSet b C) ∩ P x).card
  bundle : ∀ b e, let p := ((G.onEdges (childSet b F)).bundle e).card
                   let q := (G.bundle e).card
                   p ≤ s ∧ 2*p ≤ q+2 ∧ q ≤ 2*p+2
  omissions : ∀ b x, |(((childSet b C) \ P x).card:ℝ) -
    (Fintype.card I - (P x).card : ℕ)/2| ≤ 2*(S.size:ℝ)^(2/3:ℝ)
  walks : ∀ b x y, S.admissible x y →
    a*(1/2:ℝ)^(L+1)*(S.size:ℝ)^(L-1) ≤
      ((goodBundleGraph (G.onEdges (childSet b F)) s).finsetWalkLength L x y).card

private theorem all_counts {q s : ℕ} (maxQ : q ≤ 2*s) (σ moved : Bool)
    (ok : moved = true → 0 < q ∧ q < 2*s) :
    let f := firstCount q σ moved
    f ≤ q ∧ ∀ b, let k := groupCount b q σ moved
                 k ≤ s ∧ 2*k ≤ q+2 ∧ q ≤ 2*k+2 := by
  cases moved with
  | false =>
    cases σ <;> simp only [firstCount, groupCount, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero, Nat.sub_zero]
    all_goals constructor
    all_goals first | omega | intro b; cases b <;> simp <;> omega
  | true =>
    have h := corrected_pair q s (ok rfl).1 (ok rfl).2 σ true
    dsimp only at h ⊢
    refine ⟨by omega, fun b => ?_⟩
    cases b <;> simp only [groupCount, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem fits_of_le {D H : SimpleGraph V} (S : CoreShape V) (h : S.fits H) (sub : D ≤ H) :
    S.fits D := by
  cases S with
  | ordinary => trivial
  | bipartite A B => exact ⟨h.1, h.2.1, fun _ _ adj => h.2.2 _ _ (sub adj)⟩

omit [Fintype V] [DecidableEq V] in
private theorem admissible_odd (S : CoreShape V) {x y : V} (h : S.admissible x y) :
    correctionEndpoints S true x y := by
  cases S with
  | ordinary => trivial
  | bipartite A B => exact Or.inl h

set_option maxHeartbeats 1000000 in
theorem palette_bisection (a : ℝ) (apos : 0 < a) (L : ℕ) (odd : Odd L) (long : 3 ≤ L) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ (V E I : Type) [Fintype V] [Fintype E]
      [Fintype I] (G : Multigraph V E) (P : V → Finset I) (S : CoreShape V)
      (s : ℕ) (_ : 0 < s) (_ : m₀ ≤ S.size) (_ : S.fits G.bundleSupport) (_ : properShores S)
      (_ : G.MultiplicityLE (2*s)) (_ : ∀ x, (P x).card = G.degree x) (_ : balancedColumns P S)
      (D : SimpleGraph V) [DecidableRel D.Adj]
      (_ : ∀ e ∈ D.edgeSet, 0 < (G.bundle e).card ∧ (G.bundle e).card < 2*s)
      (_ : ∀ x y, S.admissible x y → a*(S.size:ℝ)^(L-1) ≤ (D.finsetWalkLength L x y).card),
      ∃ (C : Finset I) (F : Finset E), PaletteDivision G P S s L a C F := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, L = 2*ℓ+3 := by
    obtain ⟨j, hj⟩ := odd
    exact ⟨j-1, by omega⟩
  subst L
  let η := markingTolerance a ℓ
  have ηpos := markingTolerance_pos apos ℓ
  obtain ⟨m₀, pos, threshold⟩ := bisection_order (2*ℓ+4) (by omega) η η ηpos ηpos
  refine ⟨m₀, pos, fun V E I _ _ _ G P S s _ large fit shores cap rows columns D _ eligible many => ?_⟩
  let H := G.bundleSupport
  let q := fun e => (G.bundle e).card
  let m := S.size
  have hm : 0 < m := pos.trans_le large
  obtain ⟨big, τpos, rep, routing, prob⟩ := threshold m large
  have sub : D ≤ H := by
    rw [← SimpleGraph.edgeSet_subset_edgeSet]
    exact fun e he => (G.edge_mem_bundleSupport e).mpr (card_pos.mp (eligible e he).1)
  have fits := fits_of_le S fit sub
  obtain ⟨C, colors⟩ := ColorRounding.split_palettes P big (Overfull.PaletteShape.shore_orders H S fit).2
  obtain ⟨σ, degrees, marks⟩ := marking_all_tests H D S fit fits shores apos ℓ s q eligible many hm rep prob
  let init := fun e => (firstCount (q e) (σ e) false:ℤ)
  let g := degreeResidual H P C init
  have rs (x : V) : (P x).card = ∑ e ∈ H.incidenceFinset x, q e := (rows x).trans (G.degree_by_bundle x)
  have rc (x : V) : (g x).natAbs ≤ requestCap m := initial_residual_bound H q σ P C m rs
    (fun x => ((colors C (mem_insert_self ..)).2 x).1) degrees x
  obtain ⟨n, E, valid⟩ := shaped_pairing H S fit init P C columns
  obtain ⟨U, inside, delta, survive⟩ := repair_and_retain D S fits ℓ s q (fun e he => (eligible e he).1)
    σ g n E valid (requestCap m) (visitCap m) hm τpos rc apos routing marks
  let first := fun e => firstCount (q e) (σ e) (decide (e ∈ U))
  have qc (e : Sym2 V) : q e ≤ 2*s := by
    induction e using Sym2.inductionOn with
    | _ x y => simpa only [q, G.bundle_mk, Multigraph.multiplicity] using cap x y
  have caps (e : Sym2 V) := all_counts (qc e) (σ e) (decide (e ∈ U))
    (fun h => eligible e (inside (of_decide_eq_true h)))
  obtain ⟨F, counts⟩ := G.partition_edge_copies first (fun e => (caps e).1)
  have mult (b : Bool) (e : Sym2 V) : ((G.onEdges (childSet b F)).bundle e).card =
      groupCount b (q e) (σ e) (decide (e ∈ U)) := by
    cases b
    · exact (counts e).2
    · exact (counts e).1
  have firstRow (x : V) : (∑ e ∈ H.incidenceFinset x, first e) = (C ∩ P x).card := by
    have done := final_degree H q σ U (fun _ he => SimpleGraph.edgeSet_mono sub (inside he)) x
    rw [delta] at done
    change (∑ e ∈ H.incidenceFinset x, (first e:ℤ)) =
      (∑ e ∈ H.incidenceFinset x, init e) + (((C ∩ P x).card:ℤ) - ∑ e ∈ H.incidenceFinset x, init e) at done
    have eq : (∑ e ∈ H.incidenceFinset x, (first e:ℤ)) = (C ∩ P x).card := by omega
    exact_mod_cast eq
  refine ⟨C, F, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro b x
    rw [(G.onEdges _).degree_by_bundle_on H (G.restricted_support_le _) x]
    simp_rw [mult]
    cases b
    · change (∑ e ∈ H.incidenceFinset x, (q e-first e)) = (Cᶜ ∩ P x).card
      have eSum : (∑ e ∈ H.incidenceFinset x, (q e-first e)) + (∑ e ∈ H.incidenceFinset x, first e) =
          ∑ e ∈ H.incidenceFinset x, q e := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun e _ => Nat.sub_add_cancel (caps e).1
      have eq : Cᶜ ∩ P x = P x \ C := by ext; simp [and_comm]
      have split := card_sdiff_add_card_inter (P x) C
      rw [inter_comm, ← eq] at split
      rw [firstRow, ← rs] at eSum
      omega
    · exact firstRow x
  · intro b e
    rw [mult]
    exact (caps e).2 b
  · intro b x
    have mem : childSet b C ∈ ({C,Cᶜ} : Finset (Finset I)) := by cases b <;> simp [childSet]
    exact (((colors _ mem).2 x).2).le
  · intro b x y ad
    have lb := survive b x y (admissible_odd S ad)
    apply lb.trans
    exact_mod_cast goodWalks_le_child D (goodBundleGraph (G.onEdges (childSet b F)) s) _
      (fun e he h => by
        rw [goodBundleGraph, SimpleGraph.edgeSet_fromEdgeSet]
        refine ⟨?_, D.not_isDiag_of_mem_edgeSet he⟩
        change goodCount s ((G.onEdges (childSet b F)).bundle e).card
        rwa [mult]) (2*ℓ+3) x y

end Overfull.V64.Marking
