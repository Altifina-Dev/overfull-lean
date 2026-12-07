import Overfull.BipartiteRequests
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! The grouping of original vertices and proper request labels at the
start of the proof of v69, Lemma 5.3. -/

namespace Overfull.V69.Palette.Circulation
open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Assign each vertex to a group of least current load. -/
theorem group_weights (w : V → ℕ) {s d : ℕ} (hs : 0 < s) (cap : ∀ v, w v ≤ d) :
    ∃ g : V → Fin s, ∀ b,
      ∑ v ∈ univ.filter (fun v => g v = b), w v ≤ (∑ v, w v)/s+d := by
  classical
  let W := ∑ v, w v
  let load (S : Finset V) (g : V → Fin s) (b : Fin s) := ∑ v ∈ S.filter (fun v => g v=b), w v
  have assign (S : Finset V) : ∃ g : V → Fin s, ∀ b, load S g b ≤ W/s+d := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0,hs⟩,by simp [load]⟩
    | @insert v S fresh ih =>
      obtain ⟨g,bnd⟩ := ih
      have total : ∑ b, load S g b ≤ W := (sum_fiberwise S g w).le.trans
        (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
      have room : ∃ b, load S g b ≤ W/s := by
        by_contra! large
        have bigger := sum_le_sum (s := univ) (fun b _ => (show W/s+1 ≤ load S g b from large b))
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at bigger
        have rem := Nat.mod_add_div W s
        have rem_lt := Nat.mod_lt W hs
        nlinarith only [bigger,total,rem,rem_lt]
      obtain ⟨b,room⟩ := room
      let g' := Function.update g v b
      refine ⟨g',fun x => ?_⟩
      have old : S.filter (fun u => g' u = x) = S.filter (fun u => g u = x) := by
        apply filter_congr
        intro u hu
        rw [show g' u = g u from Function.update_of_ne (ne_of_mem_of_not_mem hu fresh) ..]
      have one : g' v = b := Function.update_self ..
      by_cases eq : b = x
      · subst x
        simp only [load,filter_insert,one,ite_true,old,sum_insert (notMem_mono (filter_subset _ _) fresh)]
        exact (Nat.add_le_add (cap v) room).trans_eq (Nat.add_comm ..)
      · simpa only [load,filter_insert,one,ite_eq_right eq,old] using bnd x
  exact assign univ

noncomputable def deg (t h : E → V) (v : V) :=
  (univ.filter (fun e => t e=v)).card + (univ.filter (fun e => h e=v)).card

theorem sum_deg (t h : E → V) : ∑ v, deg t h v = 2*Fintype.card E := by
  have total (q : E → V) : ∑ v, (univ.filter (fun e => q e=v)).card = Fintype.card E := by
    simpa using sum_card_fiberwise_eq_card_filter (univ : Finset E) (univ : Finset V) q
  simp only [deg,sum_add_distrib,total,two_mul]

/-- There are `s` group vertices and `2|E|/s+Δ` request labels. Each
label occurs at most once at each grouped source and each grouped destination. -/
theorem request_labels (t h : E → V) {s d : ℕ} (hs : 0 < s) (cap : ∀ v, deg t h v ≤ d) :
    let r := 2*Fintype.card E/s+d
    ∃ (g : V → Fin s) (label : E → Fin r),
      (∀ b, ∑ v ∈ univ.filter (fun v => g v=b), deg t h v ≤ r) ∧
      ∀ e f, label e=label f → (g (h e)=g (h f) ∨ g (t e)=g (t f)) → e=f := by
  classical
  intro r
  obtain ⟨g,perGroup⟩ := group_weights (deg t h) hs cap
  rw [sum_deg] at perGroup
  have counts (q : E → V) (b : Fin s) :
      ∑ v ∈ univ.filter (fun v => g v=b), (univ.filter (fun e => q e=v)).card =
        Fintype.card {e // g (q e)=b} := by
    simpa [Fintype.card_subtype] using
      sum_card_fiberwise_eq_card_filter (univ : Finset E) (univ.filter (fun v => g v=b)) q
  have bound (b : Fin s) := perGroup b
  simp only [deg,sum_add_distrib,counts] at bound
  obtain ⟨label,proper⟩ := Overfull.Requests.bipartite_request_coloring (fun e => g (h e))
    (fun e => g (t e)) r rfl (fun b => by have := bound b; omega) (fun b => by have := bound b; omega)
  exact ⟨g,label,perGroup,proper⟩

end Overfull.V69.Palette.Circulation
