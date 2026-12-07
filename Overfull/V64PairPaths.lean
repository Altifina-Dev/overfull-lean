import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Perm

/-! Pairing prescribed terminals in a connected graph by edge-disjoint paths.
A minimum-total-length pairing cannot use an edge on two different paths. -/

namespace Overfull.V64.PairPaths

open Finset SimpleGraph
open scoped BigOperators

variable {V : Type*} (G : SimpleGraph V)

private theorem separate_oriented {a b c d x y : V} (h : G.Adj x y)
    (p : G.Walk a b) (q : G.Walk c d)
    (hp : h.toWalk.IsSubwalk p) (hq : h.toWalk.IsSubwalk q) :
    G.dist a c + G.dist b d < p.length + q.length := by
  obtain ⟨pa,pb,rfl⟩ := hp
  obtain ⟨qa,qb,rfl⟩ := hq
  have ha := G.dist_le (pa.append qa.reverse)
  have hb := G.dist_le (pb.reverse.append qb)
  simp only [Walk.length_append, Walk.length_reverse, Adj.length_toWalk] at *
  omega

private theorem separate_opposed {a b c d x y : V} (h : G.Adj x y)
    (p : G.Walk a b) (q : G.Walk c d)
    (hp : h.toWalk.IsSubwalk p) (hq : h.symm.toWalk.IsSubwalk q) :
    G.dist a d + G.dist b c < p.length + q.length := by
  obtain ⟨pa,pb,rfl⟩ := hp
  obtain ⟨qa,qb,rfl⟩ := hq
  have ha := G.dist_le (pa.append qb)
  have hb := G.dist_le (pb.reverse.append qa.reverse)
  simp only [Walk.length_append, Walk.length_reverse, Adj.length_toWalk] at *
  omega

private theorem uncross {a b c d : V} (p : G.Walk a b) (q : G.Walk c d)
    {e : Sym2 V} (hp : e ∈ p.edges) (hq : e ∈ q.edges) :
    G.dist a c + G.dist b d < p.length + q.length ∨
    G.dist a d + G.dist b c < p.length + q.length := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have h := p.adj_of_mem_edges hp
    rcases (Walk.isSubwalk_toWalk_iff_mem_edges h).2 hp with h₁ | h₁ <;>
      rcases (Walk.isSubwalk_toWalk_iff_mem_edges h).2 hq with h₂ | h₂
    · exact Or.inl (separate_oriented G h p q h₁ h₂)
    · exact Or.inr (separate_opposed G h p q h₁ h₂)
    · exact Or.inr (separate_opposed G h.symm p q h₁ h₂)
    · exact Or.inl (separate_oriented G h.symm p q h₁ h₂)

private theorem sum_pair_le {P : Type*} [Fintype P] (f g : P → ℕ) {i j : P} (diff : i ≠ j)
    (eq : ∀ k, k ≠ i → k ≠ j → f k = g k) (hle : ∑ k, f k ≤ ∑ k, g k) :
    f i + f j ≤ g i + g j := by
  classical
  let R := (univ.erase i).erase j
  have decomp (h : P → ℕ) : ∑ k, h k = (∑ k ∈ R, h k) + h j + h i := by
    have hi := sum_erase_add (s := (univ : Finset P)) h (mem_univ i)
    have hj := sum_erase_add (s := univ.erase i) h (mem_erase.mpr ⟨diff.symm,mem_univ j⟩)
    dsimp only [R]
    omega
  have same : ∑ k ∈ R, f k = ∑ k ∈ R, g k := sum_congr rfl fun k hk =>
    eq k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
  rw [decomp f,decomp g,same] at hle
  omega

/-- Pair the members of any even list of labeled terminals, allowing repeated
vertices. Each copy occupies precisely one position and distinct pairs have
edge-disjoint shortest walks. -/
theorem pair_terminals {P I : Type*} [Fintype P] [Fintype I]
    (layout : (P × Bool) ≃ I) (atVertex : I → V) (conn : G.Connected) :
    ∃ (π : (P × Bool) ≃ I)
      (w : ∀ k : P, G.Walk (atVertex (π (k,false))) (atVertex (π (k,true)))),
      (∀ k, (w k).length = G.dist (atVertex (π (k,false))) (atVertex (π (k,true)))) ∧
        ∀ ⦃i j⦄, i ≠ j → ∀ e ∈ (w i).edges, e ∉ (w j).edges := by
  classical
  let cost (π : (P × Bool) ≃ I) (k : P) :=
    G.dist (atVertex (π (k,false))) (atVertex (π (k,true)))
  obtain ⟨π,_,best⟩ := exists_min_image (univ : Finset ((P × Bool) ≃ I))
    (fun π => ∑ k, cost π k) ⟨layout,mem_univ _⟩
  choose w hw using fun k : P => conn.exists_walk_length_eq_dist
    (atVertex (π (k,false))) (atVertex (π (k,true)))
  refine ⟨π,w,hw,?_⟩
  intro i j ij e he hf
  let τ (b : Bool) := (Equiv.swap (i,true) (j,b)).trans π
  have opt (b : Bool) : cost π i + cost π j ≤ cost (τ b) i + cost (τ b) j := by
    apply sum_pair_le _ _ ij _ (best _ (mem_univ (τ b)))
    intro k ki kj
    have fixed (v : Bool) : (Equiv.swap (i,true) (j,b)) (k,v) = (k,v) :=
      Equiv.swap_apply_of_ne_of_ne (by simp [ki]) (by simp [kj])
    simp [cost,τ,fixed]
  have opt₁ := opt false
  have opt₂ := opt true
  simp [cost,τ,Equiv.swap_apply_def,ij,Ne.symm ij] at opt₁ opt₂
  rcases uncross G _ _ he hf with lt | lt <;> rw [hw,hw] at lt
  · have sym := G.dist_comm (u := atVertex (π (i,true))) (v := atVertex (π (j,true)))
    omega
  · have sym := G.dist_comm (u := atVertex (π (j,false))) (v := atVertex (π (i,true)))
    omega

/-- Pair the terminals of either parity. Exactly one terminal is left over
when their number is odd. The nontrivial walks and the length-zero walks
are all simple paths. -/
theorem pair_component {I : Type*} [Fintype I] (v : I → V) (conn : G.Connected) :
    let m := Fintype.card I
    ∃ (π : (Fin (m%2) ⊕ Fin (m/2) × Bool) ≃ I)
      (w : ∀ k : Fin (m/2), G.Walk (v (π (.inr (k,false)))) (v (π (.inr (k,true))))),
      (∀ k, (w k).IsPath) ∧ ∀ ⦃i j⦄, i ≠ j → ∀ e ∈ (w i).edges, e ∉ (w j).edges := by
  classical
  intro m
  have size : Fintype.card (Fin (m%2) ⊕ Fin (m/2) × Bool) = Fintype.card I := by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    dsimp only [m]
    omega
  let base := Fintype.equivOfCardEq size
  obtain ⟨perm,w,dist,disjoint⟩ := pair_terminals G (Equiv.refl (Fin (m/2) × Bool))
    (fun p => v (base (.inr p))) conn
  exact ⟨(Equiv.sumCongr (Equiv.refl _) perm).trans base, w,
    fun k => (w k).isPath_of_length_eq_dist (dist k), disjoint⟩

end Overfull.V64.PairPaths
