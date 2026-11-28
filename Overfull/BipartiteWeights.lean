import Overfull.PaletteProjection
import Overfull.PaletteTransport

/-! Fractional triangle weights on a bipartite graph from its actual
odd-walk counts and the numerical palette bounds. -/

namespace Overfull.BipartiteWeights
open Finset

variable {A B C E V : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]

def star [Fintype E] [DecidableEq V] (endpt : E → V) (v : V) : Finset E :=
  univ.filter (fun e => endpt e = v)

noncomputable def residual [Fintype E] [DecidableEq V] (endpt : E → V) (P : V → Finset C)
    (w : E → C → ℝ) (v : V) (c : C) : ℝ :=
  (if c ∈ P v then 1 else 0) - ∑ e ∈ star endpt v, w e c

theorem residual_sum_colors [Fintype E] [DecidableEq V] (endpt : E → V) (P : V → Finset C)
    (w : E → C → ℝ) (rows : ∀ e, ∑ c, w e c = 1) (v : V) (size : (P v).card = (star endpt v).card) :
    ∑ c, residual endpt P w v c = 0 := by
  simp only [residual, sum_sub_distrib]
  rw [sum_comm (s := univ) (t := star endpt v)]
  simp [rows, size]

omit [Fintype C] in
theorem residual_sum_vertices [Fintype E] [Fintype V] [DecidableEq V]
    (endpt : E → V) (P : V → Finset C) (w : E → C → ℝ) (c : C) :
    ∑ v, residual endpt P w v c =
      ((univ.filter (fun v => c ∈ P v)).card : ℝ) - ∑ e, w e c := by
  simp [residual, sum_sub_distrib, star, sum_fiberwise]

omit [Fintype C] in
theorem residual_absent [Fintype E] [DecidableEq V] (endpt : E → V) (P : V → Finset C)
    (w : E → C → ℝ) (legal : ∀ e c, c ∉ P (endpt e) → w e c = 0)
    {v : V} {c : C} (absent : c ∉ P v) : residual endpt P w v c = 0 := by
  have z := sum_eq_zero (s := star endpt v) (fun e he => legal e c (by rwa [(mem_filter.mp he).2]))
  simp [residual, absent, z]

abbrev Edge (adj : A → B → Prop) := {p : A × B // adj p.1 p.2}

omit [Fintype C] [DecidableEq C] [DecidableEq B] in
private theorem sum_left (adj : A → B → Prop) [DecidableRel adj] (a : A)
    (h : A → B → ℝ) (off : ∀ u v, ¬adj u v → h u v = 0) :
    (∑ e ∈ star (fun e : Edge adj => e.val.1) a, h e.val.1 e.val.2) = ∑ v, h a v := by
  let S := univ.filter (adj a)
  have ex : ∑ e ∈ star (fun e : Edge adj => e.val.1) a, h e.val.1 e.val.2 = ∑ v ∈ S, h a v := by
    apply sum_bij (fun e _ => e.val.2)
    · intro e he
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2 ▸ e.property⟩
    · intro e he f hf same
      exact Subtype.ext (Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) same)
    · intro v hv
      exact ⟨⟨(a,v),(mem_filter.mp hv).2⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
    · intro e he
      exact congrArg (fun u => h u e.val.2) (mem_filter.mp he).2
  rw [ex]
  exact sum_subset (subset_univ S) (fun v _ hv => off a v (fun ha => hv (mem_filter.mpr ⟨mem_univ _,ha⟩)))

omit [Fintype C] [DecidableEq C] [DecidableEq A] in
private theorem sum_right (adj : A → B → Prop) [DecidableRel adj] (b : B)
    (h : A → B → ℝ) (off : ∀ u v, ¬adj u v → h u v = 0) :
    (∑ e ∈ star (fun e : Edge adj => e.val.2) b, h e.val.1 e.val.2) = ∑ u, h u b := by
  let S := univ.filter (fun u => adj u b)
  have ex : ∑ e ∈ star (fun e : Edge adj => e.val.2) b, h e.val.1 e.val.2 = ∑ u ∈ S, h u b := by
    apply sum_bij (fun e _ => e.val.1)
    · intro e he
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2 ▸ e.property⟩
    · intro e he f hf same
      exact Subtype.ext (Prod.ext same ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm))
    · intro u hu
      exact ⟨⟨(u,b),(mem_filter.mp hu).2⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
    · intro e he
      exact congrArg (fun v => h e.val.1 v) (mem_filter.mp he).2
  rw [ex]
  exact sum_subset (subset_univ S) (fun u _ hu => off u b (fun ha => hu (mem_filter.mpr ⟨mem_univ _,ha⟩)))

/-- Actual bipartite edges and their vertex--colour requests. The numerical
inequalities express the contraction and positive-weight margin. Neither
fractional weights nor an incidence-equation solver are supplied as inputs. -/
theorem fractional_weights [Nonempty A] [Nonempty B] (adj : A → B → Prop) [DecidableRel adj]
    (P : A ⊕ B → Finset C) (d q N : ℝ) (j : ℕ) (hq : 0 ≤ q) (pos : 0 < d-q) (hN : 0 < N)
    (many : ∀ a b, N ≤ ((PaletteTransport.walks adj j a b).card : ℝ))
    (equal : ∀ c, (univ.filter (fun a : A => c ∈ P (.inl a))).card =
      (univ.filter (fun b : B => c ∈ P (.inr b))).card) :
    let left := fun e : Edge adj => e.val.1
    let right := fun e : Edge adj => e.val.2
    let S := Sum.elim (star left) (star right)
    let legal := fun e : Edge adj => P (.inl (left e)) ∩ P (.inr (right e))
    let K := (2 / (Fintype.card B : ℝ) + 1 / (Fintype.card A : ℝ)) *
      (((2*j+1 : ℝ)*((Fintype.card A : ℝ)*Fintype.card B)^j)/N)
    let R := q/(d-q)
    (∀ v, (P v).card = (S v).card ∧ ((S v).card : ℝ) ≤ d) →
    (∀ e, d-q ≤ ((legal e).card : ℝ) ∧ ((legal e).card : ℝ) ≤ d ∧ ((legal e)ᶜ.card : ℝ) ≤ q) →
    (∀ v c, c ∈ P v → d-q ≤ (((S v).filter (fun e => c ∈ legal e)).card : ℝ) ∧
      (((S v).filter (fun e => c ∉ legal e)).card : ℝ) ≤ q) →
    (q + d*(q/(d-q)))*K ≤ 1/2 →
    2*((1+q/(d-q))*K*R) ≤ 1/d →
    1/(d-q) + 2*((1+q/(d-q))*K*R) ≤ 2/d →
    ∃ w : Edge adj → C → ℝ, (∀ e, (∑ c, w e c) = 1 ∧ ∀ c ∉ legal e, w e c = 0) ∧
      (∀ v c, c ∈ P v → ∑ e ∈ S v, w e c = 1) ∧
      ∀ e c, c ∈ legal e → 0 ≤ w e c ∧ w e c ≤ 2/d := by
  classical
  intro left right S legal K R sizes common incident contraction marginLo marginHi
  let I := {vc : (A ⊕ B) × C // vc.2 ∈ P vc.1}
  let col (i : I) := i.val.2
  let supp (i : I) := S i.val.1
  let w₀ e c := if c ∈ legal e then (1 : ℝ)/(legal e).card else 0
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have hr : 0 ≤ R := div_nonneg hq pos.le
  have init (e) : (∑ c, w₀ e c) = 1 ∧ ∀ c ∉ legal e, w₀ e c = 0 := by
    have nonzero := (pos.trans_le (common e).1).ne'
    constructor
    · simp [w₀, div_eq_mul_inv, nonzero]
    · intro c hc
      simp [w₀,hc]
  obtain ⟨w,rows,cols,bounded⟩ := PaletteProjection.fractional_of_unrestricted_correction
    legal supp col w₀ R K q (d-q) q d (2/d) hr hk hq pos
    (fun e => (common e).2.2) (fun e => (common e).1) (fun i => (sizes i.val.1).2)
    (fun i => (incident _ _ i.property).2) contraction
    (fun e c hc => by
      simp only [w₀,hc,ite_true]
      exact ⟨marginLo.trans (div_le_div_of_nonneg_left zero_le_one
        (pos.trans_le (common e).1) (common e).2.1),
        (add_le_add_left (div_le_div_of_nonneg_left zero_le_one pos (common e).1) _).trans marginHi⟩)
    init (fun i => PaletteProjection.initial_discrepancy legal _ _ hq pos
      (sizes i.val.1).2 (incident _ _ i.property).1 (fun e _ => ⟨(common e).1,(common e).2.1⟩)) (by
      intro w ρ hρ rows close
      let r := residual left (fun a => P (.inl a)) w
      let s := residual right (fun b => P (.inr b)) w
      have hr0 a := residual_sum_colors left (fun a => P (.inl a)) w (fun e => (rows e).1) a (sizes (.inl a)).1
      have hs0 b := residual_sum_colors right (fun b => P (.inr b)) w (fun e => (rows e).1) b (sizes (.inr b)).1
      have same (c : C) : ∑ a, r a c = ∑ b, s b c := by
        simp only [r,s,residual_sum_vertices,equal c]
      have hrB (a : A) (c : C) : |r a c| ≤ ρ := by
        by_cases hc : c ∈ P (.inl a)
        · simpa [r,residual,hc,abs_sub_comm,col,supp,S] using close (⟨(.inl a,c),hc⟩ : I)
        · rw [show r a c = 0 from residual_absent left _ w
              (fun e k bad => (rows e).2 k (fun yes => bad (mem_inter.mp yes).1)) hc,abs_zero]
          exact hρ
      have hsB (b : B) (c : C) : |s b c| ≤ ρ := by
        by_cases hc : c ∈ P (.inr b)
        · simpa [s,residual,hc,abs_sub_comm,col,supp,S] using close (⟨(.inr b,c),hc⟩ : I)
        · rw [show s b c = 0 from residual_absent right _ w
              (fun e k bad => (rows e).2 k (fun yes => bad (mem_inter.mp yes).2)) hc,abs_zero]
          exact hρ
      have paths a b := card_pos.mp (show 0 < (PaletteTransport.walks adj j a b).card by
        exact_mod_cast hN.trans_le (many a b))
      obtain ⟨hL,hR,mass,off⟩ := PaletteTransport.transport_spec adj j paths r s hr0 hs0 same
      refine ⟨fun e => PaletteTransport.transport adj j r s (left e) (right e),
        fun e => mass _ _, ?_, ?_⟩
      · rintro ⟨⟨a | b,c⟩,hc⟩
        · change (∑ e ∈ star left a, PaletteTransport.transport adj j r s e.val.1 e.val.2 c) = _
          rw [sum_left adj a _ (fun u v hn => off u v hn c), hL]
          simp [r,residual,hc,col,supp,S]
        · change (∑ e ∈ star right b, PaletteTransport.transport adj j r s e.val.1 e.val.2 c) = _
          rw [sum_right adj b _ (fun u v hn => off u v hn c), hR]
          simp [s,residual,hc,col,supp,S]
      · intro e c
        apply (PaletteTransport.transport_bound_from_walks adj j r s _ _ c N ρ hN hρ
          many (fun a => hrB a c) (fun b => hsB b c)).trans
        exact le_of_eq (by dsimp [K]; ring))
  exact ⟨w,rows,fun v c hc => cols (⟨(v,c),hc⟩ : I),bounded⟩

end Overfull.BipartiteWeights
