import Overfull.PaletteBounds
import Overfull.BoundaryCuts

/-! Extending a tight odd graph across a deleted vertex, and contracting
an odd set with exactly one crossing edge of each colour, as in Section 6.
Parallel new edges are indexed individually. -/

namespace Overfull.Saturation
open Finset PaletteBounds

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : G.lineGraph.Coloring (Fin d))

/-- At equality in the odd matching bound, every colour misses exactly one
vertex. This identifies the missing vertex for each colour separately. -/
theorem unique_missing (odd : Odd (Fintype.card V))
    (tight : G.edgeFinset.card = d*(Fintype.card V/2)) (c : Fin d) :
    ∃! v, c ∈ missingColors G f v := by
  classical
  have cap (i : Fin d) : (colorClass f i).card ≤ Fintype.card V/2 := by
    have h := card_le_univ (endpoints f i)
    rw [card_endpoints] at h
    omega
  have total : (∑ i, (colorClass f i).card) = G.edgeFinset.card := by
    calc
      _ = (univ : Finset G.edgeSet).card := (card_eq_sum_card_fiberwise
        (f := fun e : G.edgeSet => f e) (fun _ _ => mem_univ _)).symm
      _ = _ := by rw [card_univ,SimpleGraph.card_edgeSet]
  have full : (colorClass f c).card = Fintype.card V/2 := by
    by_contra ne
    have lt := sum_lt_sum (fun i (_ : i ∈ univ) => cap i)
      ⟨c,mem_univ _,lt_of_le_of_ne (cap c) ne⟩
    rw [total,tight] at lt
    simp at lt
  have single : (endpoints f c)ᶜ.card = 1 := by
    rw [card_compl,card_endpoints,full]
    obtain ⟨k,hk⟩ := odd
    omega
  obtain ⟨v,hv⟩ := card_eq_one.mp single
  have at_v (w : V) : c ∈ missingColors G f w ↔ w = v := by
    have eq := Finset.ext_iff.mp hv w
    simpa [mem_endpoints] using eq
  exact ⟨v,(at_v v).mpr rfl, fun w hw => (at_v w).mp hw⟩

/-- The new edges ending at one common vertex are put in bijection with
the colours. A colour assigned at an old vertex is missing there, so
the result is proper at both ends and retains every old edge colour. -/
theorem restore_deleted_star (odd : Odd (Fintype.card V))
    (tight : G.edgeFinset.card = d*(Fintype.card V/2))
    (a : V → ℕ) (copies : ∀ v, a v = d - G.degree v) :
    ∃ paint : (Σ v, Fin (a v)) ≃ Fin d, ∀ v i, paint ⟨v,i⟩ ∈ missingColors G f v := by
  classical
  let label (v : V) : Fin (a v) ≃ (missingColors G f v : Type _) :=
    (finCongr (by rw [copies,← card_missingColors G f v,Fintype.card_coe])).trans
      (Fintype.equivFin _).symm
  let paint (e : Σ v, Fin (a v)) := (label e.1 e.2).val
  have legal v i : paint ⟨v,i⟩ ∈ missingColors G f v := (label v i).property
  have bij : Function.Bijective paint := by
    constructor
    · rintro ⟨v,i⟩ ⟨w,j⟩ eq
      obtain ⟨u,_,unique⟩ := unique_missing G f odd tight (paint ⟨v,i⟩)
      have hvw : v = w := (unique v (legal v i)).trans (unique w (eq ▸ legal w j)).symm
      subst w
      have hij := (label v).injective (Subtype.ext eq)
      cases hij
      rfl
    · intro c
      obtain ⟨v,hv,_⟩ := unique_missing G f odd tight c
      exact ⟨⟨v,(label v).symm ⟨c,hv⟩⟩, congrArg Subtype.val ((label v).apply_symm_apply _)⟩
  exact ⟨Equiv.ofBijective paint bij,legal⟩

section Cut
variable {E W : Type*} [Fintype E] [DecidableEq W]

/-- If the edges of a multigraph form colour classes that are perfect
matchings, a cut of size d about an odd set has exactly one edge of
each colour. -/
theorem tight_odd_cut (ends : E → W × W) (color : E → Fin d) (S : Finset W)
    (odd : Odd S.card) (size : Cuts.cutSize ends S = d)
    (perfect : ∀ c, ∀ v ∈ S, Cuts.degree (fun e : {e // color e = c} => ends e.val) v = 1) :
    ∀ c, Cuts.cutSize (fun e : {e // color e = c} => ends e.val) S = 1 := by
  classical
  let hit (p : W × W) : ℤ := if p.1 ∈ S then (if p.2 ∈ S then 0 else 1)
      else (if p.2 ∈ S then 1 else 0)
  let N (c : Fin d) := Cuts.cutSize (fun e : {e // color e = c} => ends e.val) S
  have pos (c : Fin d) : 1 ≤ N c := by
    have nonneg : 0 ≤ N c := by
      change 0 ≤ ∑ e : {e // color e = c}, hit (ends e.val)
      apply sum_nonneg
      intro e _
      dsimp [hit]
      split_ifs <;> norm_num
    have h := Cuts.regular_cut (fun e : {e // color e = c} => ends e.val) S 1 (perfect c)
    change N c = _ at h
    obtain ⟨k,eqk⟩ := odd
    omega
  have all : ∑ c, N c = (d : ℤ) := by
    rw [← size]
    change (∑ c, ∑ e : {e // color e = c}, hit (ends e.val)) = ∑ e, hit (ends e)
    rw [← Fintype.sum_sigma (fun p : Σ c, {e // color e = c} => hit (ends p.2.val))]
    exact (Equiv.sigmaFiberEquiv color).sum_comp (fun e => hit (ends e))
  intro c
  by_contra neq
  change N c ≠ 1 at neq
  have lt := sum_lt_sum (fun i (_ : i ∈ univ) => pos i)
    ⟨c,mem_univ _,lt_of_le_of_ne (pos c) (Ne.symm neq)⟩
  rw [all] at lt
  simp at lt

end Cut
end Overfull.Saturation
