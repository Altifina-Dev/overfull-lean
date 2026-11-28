import Overfull.FiveAbsorption
import Overfull.FiveExceptionalSizes

/-! Step 4 with a positive auxiliary type. Among sufficiently many
edge-disjoint recorded circuits carrying at most one auxiliary edge,
one avoids all physical exceptional endpoints on its ordinary edges.
It can then absorb the exceptional system. -/

namespace Overfull.FiveActual.Exceptional

open Finset ContractCircuit FiveCorners ColorCircuits
open scoped Classical

variable {P E I : Type} [Fintype I] {A : System L P E} {R : Finset E} (X : Exceptional A R)

include X in
theorem clean_donor (real : Finset E) (cs : I→Circuit A)
    (unique : ∀ i j e,e∈(cs i).edges → e∈(cs j).edges → i=j)
    (disjoint : ∀ i,Disjoint R.val (cs i).edges)
    (loopless : ∀ e∈R,(A.left e).1≠(A.right e).1)
    (simple : ∀ i e,e∈(cs i).edges → (A.left e).1≠(A.right e).1)
    (one : ∀ i, ∃ aux : E,∀ e∈(cs i).edges,e∉real → e=aux)
    (d : ℕ) (degree : ∀ p,(real.filter (Hits A p)).card≤d) (room : 20*d<Fintype.card I) :
    ∃ i, HasDecomposition A (R.val+(cs i).edges) := by
  classical
  let Y := R.biUnion (fun e=>{A.left e,A.right e})
  let blockers (p : Port L P) := univ.filter fun i : I=>p∈footprint A real (cs i)
  have cap : Y.card≤20 := X.at_most_twenty loopless id
  have perPort (p : Port L P) : (blockers p).card≤d := by
    convert! (footprint_degree A real cs unique p).trans (degree p) using 1
    congr 1; ext i; simp [blockers]
  have blocked : (Y.biUnion blockers).card≤20*d := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _p∈Y,d := sum_le_sum (fun p _=>perPort p)
      _ ≤ 20*d := by simp only [sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right d cap
  obtain ⟨i,good⟩ : ∃ i : I,i∉Y.biUnion blockers := by
    by_contra! all
    have eq := eq_univ_of_forall all
    rw [eq,card_univ] at blocked
    omega
  refine ⟨i,X.absorb (cs i) (disjoint i) ?_ ?_⟩
  · intro e he
    rcases Multiset.mem_add.mp he with h|h
    · exact loopless e h
    · exact simple i e h
  by_cases short : (cs i).edges.card≤3
  · exact Or.inl short
  obtain ⟨aux,only⟩ := one i
  let S := (visited A (cs i)).toFinset
  have full : S.card=(cs i).edges.card :=
    (Multiset.toFinset_card_of_nodup (show (visited A (cs i)).Nodup from (cs i).simple)).trans (visited_card A _)
  obtain ⟨v,hv,vl,vr⟩ : ∃ v∈S,v≠(A.left aux).1 ∧ v≠(A.right aux).1 := by
    by_contra! covered
    have sub : S⊆{(A.left aux).1,(A.right aux).1} := by
      intro v hv
      by_cases l : v=(A.left aux).1
      · simp [l]
      · simp [covered v hv l]
    have small := (card_le_card sub).trans card_le_two
    omega
  refine Or.inr ⟨v,Multiset.mem_toFinset.mp hv,?_⟩
  intro p pv e he hit f hf share
  have ordinary : e∈real := by
    by_contra h
    obtain rfl := only e he h
    exact hit.elim (fun eq=>vl (pv.symm.trans (congrArg Prod.fst eq).symm))
      (fun eq=>vr (pv.symm.trans (congrArg Prod.fst eq).symm))
  have atY : p∈Y := by
    apply mem_biUnion.mpr
    exact ⟨f,hf,share.elim (fun eq=>by simp [←eq]) (fun eq=>by simp [←eq])⟩
  have foot := (mem_footprint A real (cs i) p).mpr ⟨e,ordinary,he,hit⟩
  exact good (mem_biUnion.mpr ⟨p,atY,mem_filter.mpr ⟨mem_univ _,foot⟩⟩)

end Overfull.FiveActual.Exceptional
