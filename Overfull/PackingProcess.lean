import Overfull.PackingEnd
import Overfull.PackingStage

/-! The finite weighted packing on a linear family of actual three-edge
sets. All numerical hypotheses concern only the sizes and the three constants
in Lemma 5.4. Every claimed triangle in the packing belongs to the input. -/

namespace Overfull.TriangleRemoval
open Finset Overfull.PackingError

variable {E V : Type*} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype V]

noncomputable def maxError (F : Finset (Finset E)) (w : Finset E → ℝ) (stars : V → Finset E)
    (M s : ℝ) (S : Finset E) : ℝ :=
  univ.sup' univ_nonempty (fun q => |deviation F w stars M s S q|)

private theorem below_max (F : Finset (Finset E)) (w : Finset E → ℝ) (stars : V → Finset E)
    (M s : ℝ) (S : Finset E) (q : E ⊕ V) : |deviation F w stars M s S q| ≤ maxError F w stars M s S :=
  le_sup' (fun j => |deviation F w stars M s S j|) (mem_univ q)

/-- The order bounds can be checked before the graph and its weights are
chosen. The tracked variables are the available triangle weights and the
degrees of all specified stars. -/
theorem finite_packing (F : Finset (Finset E)) (w : Finset E → ℝ) (stars : V → Finset E)
    {N m μ κ θ K c : ℝ} (size : (Fintype.card E : ℝ) = N) (hm : 1 ≤ m) (hμ : 0 < μ)
    (hk : 0 ≤ κ) (hθ : 0 < θ) (hc : 0 ≤ c) (K₁ : 42 ≤ K) (K₂ : 9*c*m ≤ K)
    (gap : κ*(2+K/3) < 1/4) (large : Real.exp (Real.log 4/(1/4-κ*(2+K/3))) ≤ m)
    (mesh : 3/N ≤ m^(-κ)) (weightSmall : c ≤ (m^(-κ))^2)
    (jump : θ*(3*c+2/(μ*m)) ≤ 1)
    (budget : K*((κ*Real.log m/3)/m+1/N) ≤ m^(-(1/4) : ℝ))
    (room : Fintype.card ((E ⊕ V) × Bool)*Real.exp (θ^2*((108*c+28/(μ*m))/N))^(lastRound N m κ)
      < Real.exp (θ*m^(-(1/4) : ℝ)))
    (three : ∀ t ∈ F, t.card = 3) (weights : ∀ t ∈ F, 0 ≤ w t ∧ w t ≤ c)
    (linear : ∀ a ∈ F, ∀ b ∈ F, ∀ {x y : E}, x ≠ y → x ∈ a → x ∈ b → y ∈ a → y ∈ b → a = b)
    (one : ∀ e, weight F w univ e = 1) (degrees : ∀ v, ((stars v).card : ℝ) ≤ μ*m)
    (two : ∀ v t, t ∈ F → (stars v ∩ t).card ≤ 2) :
    ∃ P ⊆ F, (P : Set (Finset E)).PairwiseDisjoint id ∧
      ∀ v, ((stars v \ P.biUnion id).card : ℝ) ≤ 3*μ*m^(1-κ) := by
  classical
  let T := lastRound N m κ
  let M := μ*m
  have mp : 0 < m := by linarith
  have hM : 0 < M := mul_pos hμ mp
  have hN : 0 < N := by rw [← size]; exact_mod_cast Fintype.card_pos
  have hK : 0 ≤ K := by linarith
  let s := survival N
  have s0 : s 0 = 1 := by simp [s,survival]
  have snext (t : ℕ) : s (t+1) = s t-3/N := by simp only [s,survival,Nat.cast_add,Nat.cast_one]; ring
  have sLo (t : ℕ) (ht : t ≤ T) : m^(-κ) ≤ s t := by
    refine (lastRound_survival hN hm hk).1.trans ?_
    apply sub_le_sub_left
    apply div_le_div_of_nonneg_right _ hN.le
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (by norm_num)
  have sHi (t : ℕ) : s t ≤ 1 := sub_le_self _ (by positivity)
  have sPos t (ht : t ≤ T) : 0 < s t := (Real.rpow_pos_of_pos mp _).trans_le (sLo t ht)
  have Tbound : (T : ℝ) ≤ N := by
    have h := sPos T le_rfl
    change 0 < 1-3*(T : ℝ)/N at h
    have h' : 3*(T : ℝ)/N < 1 := by linarith
    have := (div_lt_iff₀ hN).mp h'
    linarith
  let Z t S := deviation F w stars M (s t) S
  let er t S := maxError F w stars M (s t) S
  let X := ℕ × Finset E
  let good (x : X) := x.1 < T ∧ (x.2.card : ℝ) = N*s x.1 ∧ er x.1 x.2 ≤ (s x.1)^2/2
  let law (x : X) (h : good x) := stage F w stars x.2 hM (sPos x.1 h.1.le) (sHi x.1) hN
    (mesh.trans (sLo x.1 h.1.le)) hc (weightSmall.trans (by gcongr; exact sLo x.1 h.1.le))
    h.2.1 three weights linear degrees two (below_max F w stars M (s x.1) x.2) h.2.2
  let A (x : X) := if good x then available F x.2 else {∅}
  let p (x : X) (t : Finset E) := if good x then w t else (1:ℝ)
  let B (x : X) (q : E ⊕ V) (t : Finset E) := if h : good x then ((law x h).2 q).choose t else 0
  let step (x : X) (t : Finset E) : X := (x.1+1,x.2 \ t)
  let valid (t : ℕ) (x : X) := x.1 = t ∧ (x.2.card : ℝ) = N*s t
  let x₀ : X := (0,univ)
  let variance := (108*c+28/M)/N
  obtain ⟨x,action,start,next,track⟩ := stopped_tracking A p step B x₀ (fun t x => Z t x.2)
    (fun t x => er t x.2) m κ N K θ variance T hN hK hθ (by dsimp [variance]; positivity)
    gap large sLo Tbound budget room (by
      intro x i hi
      by_cases h : good x
      · simp only [A,ite_eq_left h] at hi
        simpa only [p,ite_eq_left h] using (weights i (mem_filter.mp hi).1).1
      · simp [p,h]) (by
      intro x
      by_cases h : good x
      · simpa [A,p,h,total] using (law x h).1
      · simp [A,p,h]) (by
      intro x q i hi
      by_cases h : good x
      · simp only [B,dite_eq_left h,abs_mul,abs_of_pos hθ]
        exact (mul_le_mul_of_nonneg_left (((((law x h).2 q).choose_spec).2.2 i (by simpa [A,h] using hi)).1)
          hθ.le).trans jump
      · simp [B,h]) (by
      intro x q
      by_cases h : good x
      · have eq := (((law x h).2 q).choose_spec).1
        simpa only [mean,div_eq_zero_iff,(law x h).1.ne',or_false,A,p,B,ite_eq_left h,dite_eq_left h] using eq
      · simp [A,p,B,h]) (by
      intro x q
      by_cases h : good x
      · have ub := (div_le_iff₀ (law x h).1).mp (((law x h).2 q).choose_spec).2.1
        simpa only [A,p,B,ite_eq_left h,dite_eq_left h,variance,total,mul_comm] using ub
      · simp [A,p,B,h,variance]; positivity) (by
      rintro (e|v)
      · simp [Z,x₀,s0,deviation,one]
      · simp [Z,x₀,s0,deviation]) (by
      intro t x
      obtain ⟨q,_,hq⟩ := exists_mem_eq_sup' (s := (univ : Finset (E ⊕ V))) univ_nonempty
        (fun q => |Z t x.2 q|)
      exact ⟨q,hq⟩) valid (by simp [valid,x₀,s0,size]) (by
      intro t ht x hx hl i hi _
      have h : good x := ⟨hx.1 ▸ ht,hx.1 ▸ hx.2,hx.1 ▸ hl⟩
      have hr : i ∈ available F x.2 := by simpa [A,h] using hi
      refine ⟨congrArg (·+1) hx.1,?_⟩
      have e := card_sdiff_add_card_eq_card (mem_filter.mp hr).2
      rw [three i (mem_filter.mp hr).1] at e
      have ec : ((x.2 \ i).card : ℝ)+3 = (x.2.card : ℝ) := by exact_mod_cast e
      change ((x.2 \ i).card : ℝ) = N*s (t+1)
      rw [snext]
      rw [hx.2] at ec
      have diff : N*(s t-3/N) = N*s t-3 := by field_simp
      linarith) (by
      intro t ht x hx hl i hi _ q
      have h : good x := ⟨hx.1 ▸ ht,hx.1 ▸ hx.2,hx.1 ▸ hl⟩
      have hr : i ∈ available F x.2 := by simpa [A,h] using hi
      have ub := ((((law x h).2 q).choose_spec).2.2 i hr).2
      simp only [B,dite_eq_left h,step,Z,snext]
      rw [← hx.1]
      apply ub.trans
      have eps := (abs_nonneg _).trans (below_max F w stars M (s x.1) x.2 q)
      have ns := mul_pos hN (sPos x.1 h.1.le)
      have kc : 9*c ≤ K/m := (le_div_iff₀ mp).mpr K₂
      dsimp only [er]
      calc
        _ ≤ (K*maxError F w stars M (s x.1) x.2 + K/m)/(N*s x.1) + K/N^2 := by
          exact add_le_add (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right K₁ eps) kc) ns.le)
            (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
        _ = _ := by ring)
  have legal (t : ℕ) (ht : t < T) : action t ∈ F ∧ action t ⊆ (x t).2 ∧ (x (t+1)).2 = (x t).2 \ action t := by
    obtain ⟨hv,he⟩ := track t ht.le
    have h : good (x t) := by unfold good; rw [hv.1]; exact ⟨ht,hv.2,he⟩
    have hr : action t ∈ available F (x t).2 := by simpa [A,h] using (next t).1
    exact ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2,congrArg Prod.snd (next t).2.2⟩
  obtain ⟨P,sub,dis,rem⟩ := terminal_packing F stars (fun t => (x t).2) action hN hm hμ hk mesh
    (fun v => by simpa [start,x₀] using degrees v) legal (fun v => by
      have ub := (below_max F w stars M (s T) (x T).2 (.inr v)).trans (track T le_rfl).2
      simpa [start,x₀,deviation,M,T] using ub)
  refine ⟨P,sub,dis,fun v => ?_⟩
  have eq : stars v ∩ (univ \ P.biUnion id) = stars v \ P.biUnion id := by ext; simp
  simpa [start,x₀,eq] using rem v

end Overfull.TriangleRemoval
