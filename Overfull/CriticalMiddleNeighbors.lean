import Overfull.CriticalMiddleRange
import Overfull.CriticalLargeDegrees

namespace Overfull.CriticalDischarging
open Finset SimpleGraph
open scoped Classical

/-- Cauchy's reciprocal-sum inequality in the form used for the selected
neighbours. Subtracting the tangent at the mean leaves a square. -/
theorem harmonic {I : Type*} (S : Finset I) (l : I → ℝ)
    (nonempty : S.Nonempty) (pos : ∀ i∈S, 0<l i) {T : ℝ} (total : ∑ i∈S,l i≤T) :
    (S.card:ℝ)^2/T ≤ ∑ i∈S, 1/l i := by
  have npos : (0:ℝ)<S.card := by exact_mod_cast card_pos.mpr nonempty
  have tp : 0<T := (sum_pos pos nonempty).trans_le total
  let b := T/S.card
  have bp : 0<b := div_pos tp npos
  have step (i) (hi : i∈S) : (2*b-l i)/b^2 ≤ 1/l i := by
    apply (div_le_div_iff₀ (sq_pos_of_pos bp) (pos i hi)).mpr
    nlinarith [sq_nonneg (b-l i)]
  have bound := sum_le_sum step
  have identity : (∑ i∈S,(2*b-l i)/b^2) =
      (S.card*(2*b) - ∑ i∈S,l i)/b^2 := by
    simp only [div_eq_mul_inv,←sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_assoc]
  rw [identity] at bound
  apply le_trans _ bound
  have eq : (S.card:ℝ)^2/T=(S.card*(2*b)-T)/b^2 := by
    dsimp only [b]; field_simp; ring
  rw [eq]
  exact div_le_div_of_nonneg_right (sub_le_sub_left total _) (sq_nonneg _)

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A neighbour with at most s defects pays at least (D-q)/s if the
vertex receiving the charge has degree below q and s ≤ D-q. -/
theorem neighbor_payment {q s : ℝ} (sp : 0<s) (room : s≤G.maxDegree-q)
    {x z : V} (low : (G.degree x:ℝ)<q) (adj : G.Adj x z)
    (cost : (G.maxDegree:ℝ)-G.degree z+(lowerNeighbors G q z).card≤s) :
    ((G.maxDegree:ℝ)-q)/s ≤ firstPayment G q z x := by
  have mem : x∈lowerNeighbors G q z := mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr adj.symm,low⟩
  have lp : (0:ℝ)<(lowerNeighbors G q z).card := by exact_mod_cast card_pos.mpr ⟨_,mem⟩
  have deg : (G.degree z:ℝ) ≤ G.maxDegree := by exact_mod_cast G.degree_le_maxDegree z
  have ub : ((lowerNeighbors G q z).card:ℝ) ≤ s := by linarith
  rw [firstPayment,ite_eq_left mem]
  apply (div_le_div_iff₀ sp lp).mpr
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) sp.le)
  nlinarith [mul_nonneg (sub_nonneg.mpr room) (sub_nonneg.mpr ub),
    mul_le_mul_of_nonneg_right cost sp.le]

/-- Three bounds on the two classes of neighbours imply the whole
intermediate-degree charge estimate. They concern counts in the original
graph and can be obtained from a colouring minimizing the number p. -/
theorem intermediate_graph {e : ℝ} (ep : 0<e) (x : V)
    (d1 : 1<G.degree x) (small : (G.degree x:ℝ)≤e*G.maxDegree)
    (low : (G.degree x:ℝ)<(1-e)*G.maxDegree) (cutoff : 1≤e^3*G.degree x)
    (S : Finset V) (ns : S⊆G.neighborFinset x) (ne : S.Nonempty) (p t : ℕ)
    (count : S.card+p+1=G.degree x) (pt : t≤p)
    (defects : ∀ z∈G.neighborFinset x, (G.maxDegree:ℝ)-G.degree z+
      (lowerNeighbors G ((1-e)*G.maxDegree) z).card ≤ S.card)
    (high : ∀ z∈S, (G.maxDegree:ℝ)-p+t≤G.degree z)
    (extra : (∑ z∈S,(lowerNeighbors G ((1-e)*G.maxDegree) z).card) ≤ S.card+t) :
    (1-e)*(G.maxDegree:ℝ) ≤ firstCharge G ((1-e)*G.maxDegree) x := by
  classical
  let q := (1-e)*G.maxDegree
  let a := e*G.maxDegree-p+t
  let b := e*G.maxDegree/S.card
  let l (z : V) : ℝ := (lowerNeighbors G q z).card
  let pay (z) := firstPayment G q z x
  let O := G.neighborFinset x \ S
  have eq : (S.card:ℝ)+p+1=G.degree x := by exact_mod_cast count
  have sz : (0:ℝ)<S.card := by exact_mod_cast card_pos.mpr ne
  have ap : 0≤a := by dsimp only [a]; linarith [Nat.cast_nonneg (α:=ℝ) t]
  have lm (z) (hz : z∈G.neighborFinset x) : x∈lowerNeighbors G q z :=
    mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp hz).symm,low⟩
  have lp (z) (hz : z∈G.neighborFinset x) : 0<l z := by
    dsimp [l]; exact_mod_cast card_pos.mpr ⟨_,lm z hz⟩
  have oh (z) (hz : z∈O) : b≤pay z := by
    obtain ⟨ng,_⟩ := mem_sdiff.mp hz
    have hh := neighbor_payment G sz (q:=q) (by dsimp [q]; nlinarith)
      low ((G.mem_neighborFinset ..).mp ng) (defects z ng)
    convert hh using 1; dsimp only [b,q]; ring
  have sh (z) (hz : z∈S) : a/l z≤pay z := by
    change a/l z≤firstPayment G q z x
    rw [firstPayment,ite_eq_left (lm z (ns hz))]
    apply div_le_div_of_nonneg_right _ (lp z (ns hz)).le
    apply le_trans _ (le_max_left _ _)
    dsimp only [a,q]; linarith [high z hz]
  have ll : (∑ z∈S,l z) ≤ S.card+t := by dsimp [l,q]; exact_mod_cast extra
  have harm := harmonic S l ne (fun i hi => lp i (ns hi)) ll
  have sl : a*S.card^2/(S.card+t) ≤ ∑ z∈S,pay z := calc
    _ = a*(S.card^2/(S.card+t)) := by ring
    _ ≤ a*∑ z∈S,1/l z := mul_le_mul_of_nonneg_left harm ap
    _ = ∑ z∈S,a/l z := by simp [mul_sum,div_eq_mul_inv]
    _ ≤ _ := sum_le_sum sh
  have oc : O.card=p+1 := by
    dsimp [O]; rw [card_sdiff_of_subset ns,G.card_neighborFinset_eq_degree]; omega
  have ol := sum_le_sum oh
  rw [sum_const,nsmul_eq_mul,oc,Nat.cast_add,Nat.cast_one] at ol
  have input := middle_range_bound (D:=(G.maxDegree:ℝ)) (p:=(p:ℝ)) (t:=(t:ℝ)) ep
    (by exact_mod_cast d1) (Nat.cast_nonneg _) (by exact_mod_cast pt)
    (by linarith) small cutoff
  rw [show (G.degree x:ℝ)-p-1=S.card by linarith] at input
  have complete : ∑ z∈S,pay z+∑ z∈O,pay z = ∑ z∈G.neighborFinset x,pay z := by
    dsimp only [O]; rw [add_comm,sum_sdiff ns]
  have pos (z : V) : 0≤pay z := by dsimp [pay,firstPayment]; split <;> positivity
  have whole := sum_le_sum_of_subset_of_nonneg (subset_univ (G.neighborFinset x))
    (f:=pay) (fun z _ _ => pos z)
  have out (z : V) : firstPayment G q x z=0 := by
    have lx : (G.degree x:ℝ)≤q := low.le
    simp [firstPayment,lx]
  change _≤firstCharge G q x
  simp only [firstCharge,nextCharge,out,sum_const_zero,sub_zero]
  change _≤(G.degree x:ℝ)+∑ z,pay z
  dsimp only [a] at sl
  have eqb : (p+1:ℝ)*b=(p+1)*e*G.maxDegree/S.card := by dsimp [b]; ring
  rw [eqb] at ol
  linarith [Nat.cast_nonneg (α:=ℝ) (G.degree x)]

end Overfull.CriticalDischarging
