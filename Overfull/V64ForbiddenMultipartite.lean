import Overfull.V64SharpConnectedRounds
import Overfull.V64ForbiddenBlowup
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! The complete (k+1)-partite gadget, with 2m vertices in every part,
obtained from the nonzero rounds of K_{2k+2} by cloning. -/

namespace Overfull.V64.ForbiddenExamples

open Finset ReplacementGadget
open scoped Classical

variable (k : ℕ)

private abbrev zeroFactor := ReplacementGadget.graph ({0} : Finset (Core k))
private abbrev Part := (zeroFactor k).edgeSet

private def part (v : Vertex k) : Part k :=
  ⟨s(v,mate 0 v),⟨(mate_ne _ _).symm,mem_singleton.mpr (round_mate _ _)⟩⟩

private theorem part_join {u v : Vertex k} (h : (zeroFactor k).Adj u v) : (part k u).val = s(u,v) := by
  have eq : mate 0 u = v := (mem_singleton.mp h.2) ▸ mate_round h.1
  exact congrArg (fun w => s(u,w)) eq

private theorem part_card : Fintype.card (Part k) = k+1 := by
  let H := zeroFactor k
  have deg (v : Vertex k) : H.degree v = 1 := by
    obtain ⟨u,adj,unique⟩ := single_perfect (0 : Core k) v
    apply card_eq_one.mpr
    refine ⟨u,?_⟩
    ext x
    rw [SimpleGraph.mem_neighborFinset,mem_singleton]
    exact ⟨unique _,fun eq => eq ▸ adj⟩
  have all := H.sum_degrees_eq_twice_card_edges
  have n : Fintype.card (Vertex k) = 2*k+2 := by simp [Vertex,Core,ZMod.card]
  have sum : (∑ v, H.degree v) = 2*k+2 := by simp only [deg,sum_const,card_univ,nsmul_eq_mul,mul_one,n,Nat.cast_id]
  have eq : 2*k+2 = 2*Fintype.card H.edgeSet := sum.symm.trans (all.trans (congrArg (2*·) H.edgeFinset_card))
  change Fintype.card H.edgeSet = _
  omega

noncomputable def partColor : Vertex k → Fin (k+1) := (Fintype.equivFinOfCardEq (part_card k)) ∘ part k

theorem two_part_vertices (j : Fin (k+1)) :
    ∃ a b : Vertex k, a ≠ b ∧ partColor k a = j ∧ partColor k b = j := by
  let idx := Fintype.equivFinOfCardEq (part_card k)
  let p := idx.symm j
  let a := p.val.out.1
  let b := p.val.out.2
  have pair : s(a,b) = p.val := p.val.out_eq
  have adj : (zeroFactor k).Adj a b := (show s(a,b) ∈ (zeroFactor k).edgeSet from pair ▸ p.property)
  refine ⟨a,b,adj.ne,?_,?_⟩
  · exact (congrArg idx (Subtype.ext ((part_join k adj).trans pair))).trans (idx.apply_symm_apply _)
  · exact (congrArg idx (Subtype.ext ((part_join k adj.symm).trans ((Sym2.eq_swap ..).trans pair)))).trans (idx.apply_symm_apply _)

private noncomputable def rounds := (univ : Finset (SharpRounds.Round k 1)).erase (0,0)

private theorem round_count : (rounds k).card = 2*k := by
  simp [rounds,SharpRounds.Round,Core,ZMod.card]

private theorem base_color {e : SharpRounds.Labels (rounds k)} :
    partColor k ((SharpRounds.graph (rounds k)).ends e).1 ≠ partColor k ((SharpRounds.graph (rounds k)).ends e).2 := by
  let u := e.2.val.out.1
  let v := e.2.val.out.2
  have adj : (ReplacementGadget.graph {e.1.val.1}).Adj u v := by
    change s(u,v) ∈ (ReplacementGadget.graph {e.1.val.1}).edgeSet
    rw [show s(u,v) = e.2.val from e.2.val.out_eq]
    exact e.2.property
  have nonzero : e.1.val.1 ≠ 0 := fun h =>
    (mem_erase.mp e.1.property).1 (Prod.ext h (Subsingleton.elim _ _))
  intro clash
  have eq := congrArg Subtype.val ((Fintype.equivFinOfCardEq (part_card k)).injective clash)
  change s(u,mate 0 u) = s(v,mate 0 v) at eq
  rcases Sym2.eq_iff.mp eq with a | b
  · exact adj.ne a.1
  · exact nonzero ((mem_singleton.mp adj.2).symm.trans (b.2 ▸ round_mate (0 : Core k) u))

private theorem base_joins {u v : Vertex k} (diff : partColor k u ≠ partColor k v) :
    ∃ e, (SharpRounds.graph (rounds k)).Joins u v e := by
  have ne : u ≠ v := fun eq => diff (congrArg _ eq)
  have nonzero : round u v ≠ 0 := by
    intro eq
    have adj : (zeroFactor k).Adj u v := ⟨ne,mem_singleton.mpr eq⟩
    exact diff (congrArg (Fintype.equivFinOfCardEq (part_card k)) (Subtype.ext
      ((part_join k adj).trans ((Sym2.eq_swap ..).trans (part_join k adj.symm).symm))))
  exact SharpRounds.exists_join (rounds k) (i := round u v) (a := 0)
    (mem_erase.mpr ⟨fun h => nonzero (congrArg Prod.fst h),mem_univ _⟩) ne rfl

variable (m : ℕ) [NeZero m]

noncomputable abbrev multipartite := (SharpRounds.graph (rounds k)).cloneGraph m

theorem multipartite_data :
    (multipartite k m).order = 2*(k+1)*m ∧ (multipartite k m).MultiplicityLE 1 ∧
    (multipartite k m).Regular (2*k*m) ∧ (multipartite k m).OneFactorization (2*k*m) ∧
    (∀ e, partColor k ((multipartite k m).ends e).1.1 ≠ partColor k ((multipartite k m).ends e).2.1) ∧
    (∀ u v : Vertex k × ZMod m, partColor k u.1 ≠ partColor k v.1 → ∃ e, (multipartite k m).Joins u v e) := by
  let H := SharpRounds.graph (rounds k)
  obtain ⟨reg,factor⟩ := H.clone_factorization m (SharpRounds.factorization (rounds k))
  rw [round_count] at reg factor
  refine ⟨(H.order_cloneGraph m).trans (by rw [show H.order = 2*k+2 from SharpRounds.order _]; ring),
    H.simple_cloneGraph m (SharpRounds.multiplicityLE _),reg,factor,fun _ => base_color _,?_⟩
  intro u v diff
  obtain ⟨e,join⟩ := base_joins k diff
  exact H.clones_join m join u.2 v.2

end Overfull.V64.ForbiddenExamples
