import Overfull.BoundaryFiveShore
import Overfull.RegularAssembly

/-! The two boundary theorems have the same remaining recolouring problem
once the exceptional five-label slack has been verified in each host. -/

namespace Overfull.BoundaryApplication

open Finset SimpleGraph
open scoped Classical

/-- The data for the native private-leaf recolouring. The only host-order
input in that recolouring is a positive cut at an available five-label shore. -/
structure BoundaryRepairData {n d k : ℕ} (α : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (part : Fin n → Option (Fin k)) : Prop where
  parts : 1 ≤ k ∧ k ≤ 4 ∧ ∀ i, ∃ v, part v = some i
  inside : ∀ i u, part u = some i →
    (1-α)*d ≤ ((univ.filter (fun v => part v = some i ∧ G.Adj u v)).card:ℝ)
  exceptional_count : ((univ.filter (fun v => part v = none)).card : ℝ) ≤ α * d
  exceptional_degree : ∀ u, part u = none → (boundaryGraph G d part).degree (.inl u) = d
  other_degree : ∀ u, part u ≠ none → ((boundaryGraph G d part).degree (.inl u) : ℝ) ≤ α * d
  leaf_degree : ∀ l, ((boundaryGraph G d part).degree (.inr l) : ℝ) ≤ α * d
  edges : ((boundaryGraph G d part).edgeFinset.card : ℝ) ≤ α * d ^ 2
  degree_parity : ∀ S, WholeParts part S →
    (∑ v ∈ S, ((boundaryGraph G d part).degree (.inl v) : ℤ)) % 2 = ((d : ℤ) * S.card) % 2
  leaf_parity : (Fintype.card (Σ v, Fin (d - G.degree v)) : ℤ) % 2 = ((d : ℤ) * n) % 2
  cuts : ∀ S, WholeParts part S →
    let B := graphCutEdges (boundaryGraph G d part) (originalLift S)
    (Odd S.card → d ≤ B.card) ∧ (Even S.card → ∀ v, 2 * (B.filter (fun e => v ∈ e)).card ≤ B.card)
  initial : ∃ C : (boundaryGraph G d part).lineGraph.Coloring (Fin d), ∃ bad : Finset (Fin d),
    bad.card ≤ 2 ∧ (∀ v, part v = none → ∀ c, c ∉ missingAt C (.inl v)) ∧
    ∀ c ∉ bad, (∀ i, Even (univ.filter (fun v => part v = some i ∧ c ∈ missingAt C (.inl v))).card) ∧
      (univ.filter (fun l => c ∉ missingAt C (.inr l))).card % 2 = n % 2
  absorb : FiveShoreSlack G d part

/-- The common remaining two-colour recolouring with an actual positive
five-label shore available in the zero-target case. -/
def CorrectBoundaryParity : Prop :=
  ∃ (α : ℝ) (D : ℕ), 0<α ∧ α<1 ∧ ∀ {n d k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (part : Fin n → Option (Fin k)), D ≤ d → BoundaryRepairData (d := d) α G part →
    ∃ C : (boundaryGraph G d part).lineGraph.Coloring (Fin d),
      ∀ i c, Even (univ.filter (fun v => part v=some i ∧ c ∈ missingAt C (.inl v))).card

theorem general_boundary_of_parity (repair : CorrectBoundaryParity) : BoundaryColoringTheorem := by
  apply boundary_of_two_color_correction
  obtain ⟨α,D,ha,ha',fix⟩ := repair
  refine ⟨α,D,ha,ha',?_⟩
  intro n d k G _ part large h
  exact fix G part large
    ⟨h.parts,h.inside,h.exceptional_count,h.exceptional_degree,h.other_degree,h.leaf_degree,h.edges,
      h.degree_parity,h.leaf_parity,h.cuts,h.initial,general_five_shore_slack part h.host_degree (by simpa using h.order_bound)⟩

/-- §4.3 transfers the hypotheses on the embedded subgraph into the same
repair theorem while retaining the omitted vertices when measuring label five. -/
theorem regular_boundary_of_parity (repair : CorrectBoundaryParity) : RegularAssembly.AmbientBoundaryTheorem := by
  obtain ⟨α,D,ha,ha',fix⟩ := repair
  obtain ⟨t,ht⟩ := exists_nat_gt (1/α)
  refine ⟨α/7,max (max D t) 8,by positivity,by linarith,by omega,?_⟩
  intro N n d k R _ G _ inc reg even threshold omitted part hk₁ hk₂ nonempty no small dense critical
  have hd : G.maxDegree ≤ d := G.maxDegree_le_of_forall_degree_le d fun v => (inc.degree_le v).trans (reg.degree_eq _).le
  have ord : 2*(N/10) ≤ d := by omega
  have Nbound := (regular_order_bound N d even).mp ord
  have nd : n ≤ 6*d := by omega
  have one : 1 ≤ α*(d:ℝ) := by
    have inv := (div_lt_iff₀ ha).mp ht
    have less : (t:ℝ)≤d := by exact_mod_cast (by omega : t≤d)
    nlinarith [mul_le_mul_of_nonneg_left less ha.le]
  let J := boundaryGraph G d part
  have outside (v : Fin n) (hv : part v ≠ none) : (J.degree (.inl v):ℝ) ≤ α/7*d := by
    obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp hv
    have rr : (J.degree (.inl v):ℝ) + (univ.filter (fun w => part w=some i ∧ G.Adj v w)).card = d := by
      exact_mod_cast degree_in_part G part hd hi
    linarith [dense i v hi]
  have scale : α/7*(d:ℝ) ≤ α*d := by nlinarith [mul_nonneg ha.le (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  have total : (J.edgeFinset.card:ℝ) ≤ α*d^2 := by
    have cover : (J.edgeFinset.card:ℝ) ≤ ∑ v : Fin n, (J.degree (.inl v):ℝ) := by
      exact_mod_cast edge_count_le G (d := d) part
    let U := univ.filter (fun v => part v=none)
    have split := sum_filter_add_sum_filter_not (s := univ) (fun v : Fin n => part v=none) (fun v => (J.degree (.inl v):ℝ))
    rw [←split] at cover
    have exc : ∑ v ∈ U, (J.degree (.inl v):ℝ) = U.card*d := by
      calc
        _ = ∑ _v ∈ U, (d:ℝ) := sum_congr rfl (fun v hv => by
          rw [show J.degree (.inl v)=d from boundary_degree_exceptional G d hd part (mem_filter.mp hv).2])
        _ = _ := by simp
    have other := sum_le_sum (s := univ.filter (fun v : Fin n => part v≠none)) (fun v hv => outside v (mem_filter.mp hv).2)
    simp only [sum_const,nsmul_eq_mul] at other
    have ns := card_filter_le univ (fun v : Fin n => part v≠none)
    simp only [card_univ,Fintype.card_fin] at ns
    have nr : ((univ.filter (fun v : Fin n => part v≠none)).card:ℝ) ≤ 6*d := by exact_mod_cast ns.trans nd
    have hpos : 0≤α/7*(d:ℝ) := by positivity
    have first : (U.card:ℝ)*d ≤ (α/7*d)*d := mul_le_mul_of_nonneg_right small (by positivity)
    rw [show ∑ v ∈ univ.filter (fun w : Fin n => part w=none), (J.degree (.inl v):ℝ) = U.card*d from exc] at cover
    nlinarith [mul_le_mul_of_nonneg_right nr hpos]
  obtain ⟨i,x,y,hx,hy,xy,⟨f⟩⟩ := critical
  have initial := initial_boundary_part_parity hd part hx hy xy f
  have leaves := leaf_count G hd
  simp only [Fintype.card_fin] at initial leaves
  have slack := regular_five_shore_slack part inc reg hd (by simpa) (by simpa) (by simpa)
  obtain ⟨C,correct⟩ := fix G part (by omega : D≤d)
    ⟨⟨hk₁,hk₂,nonempty⟩,fun i v hv => by linarith [dense i v hv],small.trans scale,
      fun _ => boundary_degree_exceptional G d hd part,
      fun v hv => (outside v hv).trans scale,fun l => by rw [attachPrivateLeaves_degree_leaf]; simpa using one,
      total,degree_sum_parity G part hd,by omega,boundary_cut_conditions G part hd no,initial,slack⟩
  exact ⟨C,by simpa [missingAt] using correct⟩

theorem both_boundaries_of_parity (repair : CorrectBoundaryParity) :
    BoundaryColoringTheorem ∧ RegularAssembly.AmbientBoundaryTheorem :=
  ⟨general_boundary_of_parity repair,regular_boundary_of_parity repair⟩

end Overfull.BoundaryApplication
