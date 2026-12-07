import Overfull.V64GeneralClassPackingDense
import Overfull.V64ApplicationsScaling

/-! The residual cubic graph in Corollary 11.5 has exactly six indexed
perfect matchings which cover each of its original copies twice. -/

namespace Overfull.V64

open Finset PetersenWeights
open scoped Classical

namespace Multigraph

variable {V E : Type*} [Fintype E] {G : Overfull.V64.Multigraph V E}

theorem perfectMatchingCover_degree {t k : ℕ} (cover : G.PerfectMatchingCover t k) (v : V) :
    G.degree v * t = k := by
  classical
  obtain ⟨M,perfect,occurs⟩ := cover
  have one (i : Fin k) : ((G.incidentEdges v).filter (· ∈ M i)).card = 1 := by
    obtain ⟨e,he,inc⟩ := (perfect i).2 v
    apply card_eq_one.mpr
    refine ⟨e,?_⟩
    ext f
    rw [mem_filter,G.mem_incidentEdges,mem_singleton]
    exact ⟨fun ⟨hf,hit⟩ => (perfect i).1 hit he hf inc,fun eq => eq ▸ ⟨inc,he⟩⟩
  have split : (∑ e ∈ G.incidentEdges v, (univ.filter fun i => e ∈ M i).card) =
      ∑ i, ((G.incidentEdges v).filter (· ∈ M i)).card := by simp only [card_filter]; rw [sum_comm]
  simpa only [occurs,one,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_id,Nat.mul_one,degree] using split

end Multigraph

namespace MatchingPackingData

variable {V E : Type*} [Fintype E] {G : Multigraph V E} {D : ℕ} (p : MatchingPackingData G D)

noncomputable def residual : Finset E := univ.filter (fun e => p.label e = none)
noncomputable def extraSet (j : Row) (k : ℕ) : Finset E := univ.filter (fun e => p.label e = some (j,k))
noncomputable def rowSet (j : Row) : Finset E := p.residual.filter (fun e => p.slot e ∈ rowSlots j)

theorem mem_residual {e : E} : e ∈ p.residual ↔ p.label e = none := by simp [residual]
theorem mem_extraSet {e : E} {j : Row} {k : ℕ} : e ∈ p.extraSet j k ↔ p.label e = some (j,k) := by simp [extraSet]
theorem mem_rowSet {e : E} {j : Row} : e ∈ p.rowSet j ↔ p.label e = none ∧ p.slot e ∈ rowSlots j := by simp [rowSet,residual]

theorem extra_perfect {j : Row} {k : ℕ} (hk : k < p.count j) : G.IsPerfectMatching (p.extraSet j k) := by
  constructor
  · intro v e f he hf ae af
    obtain ⟨x,_,uniq⟩ := p.extra j k hk v
    exact (uniq e ⟨ae,p.mem_extraSet.mp he⟩).trans (uniq f ⟨af,p.mem_extraSet.mp hf⟩).symm
  · intro v
    obtain ⟨e,⟨he,mem⟩,_⟩ := p.extra j k hk v
    exact ⟨e,p.mem_extraSet.mpr mem,he⟩

theorem row_perfect (j : Row) : G.IsPerfectMatching (p.rowSet j) := by
  constructor
  · intro v e f he hf ae af
    obtain ⟨x,_,uniq⟩ := p.base j v
    exact (uniq e ⟨ae,p.mem_rowSet.mp he⟩).trans (uniq f ⟨af,p.mem_rowSet.mp hf⟩).symm
  · intro v
    obtain ⟨e,⟨he,mem⟩,_⟩ := p.base j v
    exact ⟨e,p.mem_rowSet.mpr mem,he⟩

theorem residual_cover : (G.onEdges p.residual).PerfectMatchingCover 2 6 := by
  classical
  let R (j : Row) := univ.filter (fun e : p.residual => p.slot e.val ∈ rowSlots j)
  have mem (j : Row) (e : p.residual) : e ∈ R j ↔ e.val ∈ p.rowSet j := by
    simp [R,p.mem_rowSet,p.mem_residual.mp e.property]
  refine ⟨R,?_,?_⟩
  · intro j
    refine ⟨fun {v e f} he hf ae af => Subtype.ext ((p.row_perfect j).1 ((mem j e).mp he) ((mem j f).mp hf) ae af),?_⟩
    intro v
    obtain ⟨e,he,hit⟩ := (p.row_perfect j).2 v
    have inR : e ∈ p.residual := p.mem_residual.mpr (p.mem_rowSet.mp he).1
    exact ⟨⟨e,inR⟩,(mem j _).mpr he,hit⟩
  · intro e
    let s := p.slot e.val
    have eq : univ.filter (fun i => e ∈ R i) = {(rows s).1,(rows s).2} := by
      ext i
      simp [R,s,row_mem]
    convert (congrArg card eq).trans (card_pair (rows_of_edges.1 s)) using 1
    congr 3

theorem residual_regular : (G.onEdges p.residual).Regular 3 := by
  intro v
  have h := Multigraph.perfectMatchingCover_degree p.residual_cover v
  omega

theorem residual_feasible : (G.onEdges p.residual).Feasible 3 := by
  obtain ⟨M,perfect,occurs⟩ := p.residual_cover
  exact (G.onEdges p.residual).feasible_of_matchingCover (t := 2) (by decide) ⟨M,fun j => (perfect j).1,occurs⟩

end MatchingPackingData
end Overfull.V64
