import Overfull.V69CoverCriticalDegrees
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The discharging bound in Lemma 13.4. Every non-cover vertex sends a
total of one, split equally between its incident physical edge copies. -/

namespace Overfull.V69.Cover

open Finset Overfull.V64
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E)

def VertexCover (S : Finset V) : Prop := ∀ e, (G.ends e).1 ∈ S ∨ (G.ends e).2 ∈ S

private abbrev Dart := (v : V) × ↥(G.incidentEdges v)

private noncomputable def reverseDart (d : Dart G) : Dart G :=
  ⟨G.otherEnd d.1 d.2.val,⟨d.2.val,G.mem_incidentEdges.mpr (G.otherEnd_incident ..)⟩⟩

omit [Fintype V] in
private theorem reverse_twice (d : Dart G) : reverseDart G (reverseDart G d) = d := by
  obtain ⟨v,e⟩ := d
  dsimp only [reverseDart]
  apply Sigma.ext (G.otherEnd_otherEnd (G.mem_incidentEdges.mp e.property))
  refine (Subtype.heq_iff_coe_eq ?_).mpr ?_
  · intro k
    change (k ∈ G.incidentEdges (G.otherEnd (G.otherEnd v e.val) e.val)) ↔ _
    rw [G.otherEnd_otherEnd (G.mem_incidentEdges.mp e.property)]
  · rfl

noncomputable def share (S : Finset V) (v : V) : ℚ := if v ∈ S then 0 else 1/(G.degree v : ℚ)

noncomputable def receives (S : Finset V) (x : V) : ℚ :=
  ∑ e ∈ G.incidentEdges x, share G S (G.otherEnd x e)

private theorem all_received (S : Finset V) (positive : ∀ v, 0 < G.degree v) :
    (∑ x, receives G S x) = ((univ \ S).card : ℚ) := by
  let rev : Dart G ≃ Dart G := Function.Involutive.toPerm _ (reverse_twice G)
  have reindex := rev.sum_comp (fun d => share G S d.1)
  have changeSum (f : Dart G → ℚ) : (∑ d, f d) = ∑ x, ∑ e : G.incidentEdges x, f ⟨x,e⟩ := by
    exact Fintype.sum_sigma ..
  calc
    _ = ∑ d : Dart G, share G S (rev d).1 := by
      rw [changeSum]
      apply sum_congr rfl
      intro x _
      exact (sum_coe_sort (G.incidentEdges x) (fun k => share G S (G.otherEnd x k))).symm
    _ = ∑ d : Dart G, share G S d.1 := reindex
    _ = ∑ x, if x ∈ S then (0 : ℚ) else 1 := by
      rw [changeSum]
      apply sum_congr rfl
      intro x _
      have pos : (G.degree x : ℚ) ≠ 0 := by exact_mod_cast (positive x).ne'
      by_cases inside : x ∈ S
      · simp [share,inside]
      · simp [share,inside]
        exact mul_inv_cancel₀ pos
    _ = _ := by
      have h : univ \ S = univ.filter (fun x => x ∉ S) := by ext; simp
      rw [h,card_eq_sum_ones]
      push_cast
      rw [sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases hx : x ∈ S <;> simp [hx]

omit [Fintype V] in
private theorem zero_outside (S : Finset V) (cover : VertexCover G S) {x : V} (away : x ∉ S) :
    receives G S x = 0 := by
  apply sum_eq_zero
  intro e he
  have inside : G.otherEnd x e ∈ S := by
    have hc := cover e
    rcases G.mem_incidentEdges.mp he with h | h <;> rw [h] at away ⊢
    · simpa [Multigraph.otherEnd] using hc.resolve_left away
    · simpa [Multigraph.otherEnd,G.loopless] using hc.resolve_right away
  simp [share,inside]

omit [Fintype V] in
private theorem share_le {S : Finset V} {v : V} {k : ℕ} (kp : 0 < k)
    (degree : v ∉ S → k ≤ G.degree v) : share G S v ≤ 1/(k : ℚ) := by
  by_cases inside : v ∈ S
  · simp [share,inside]
  · simp only [share,inside,ite_false]
    exact one_div_le_one_div_of_le (by exact_mod_cast kp) (by exact_mod_cast degree inside)

private theorem receive_lt_two {D : ℕ} (S : Finset V) (bound : ∀ v, G.degree v ≤ D)
    (bad : ¬G.Colorable D) (deletion : ∀ e, (G.onEdges (univ.erase e)).Colorable D)
    (positive : ∀ v, 0 < G.degree v) (x : V) : receives G S x < 2 := by
  let I := G.incidentEdges x
  let O := I.filter (fun k => G.otherEnd x k ∉ S)
  by_cases empty : O.Nonempty
  · obtain ⟨e,he,minDeg⟩ := exists_min_image O (fun k => G.degree (G.otherEnd x k)) empty
    let v := G.otherEnd x e
    let m := G.degree v
    let k := D-m+1
    have atX : G.Incident x e := G.mem_incidentEdges.mp (mem_filter.mp he).1
    have full := critical_degree e atX (G.otherEnd_incident x e) (G.otherEnd_ne atX).symm
      bound bad (deletion e)
    obtain ⟨T,sub,ct⟩ := exists_subset_card_eq full
    have high : T ⊆ I := sub.trans (filter_subset ..)
    have degreeT (j) (hj : j ∈ T) : k ≤ G.degree (G.otherEnd x j) := (mem_filter.mp (sub hj)).2
    have degreeRest (j) (hj : j ∈ I) (outside : G.otherEnd x j ∉ S) : m ≤ G.degree (G.otherEnd x j) :=
      minDeg j (mem_filter.mpr ⟨hj,outside⟩)
    have mp : 0 < m := positive v
    have kp : 0 < k := Nat.succ_pos _
    have rest : (I \ T).card ≤ m-1 := by
      rw [card_sdiff_of_subset high,ct]
      change G.degree x - (D-G.degree v+1) ≤ m-1
      have := bound x
      have := bound v
      change 0 < G.degree v at mp
      dsimp [m]
      omega
    let weight (i : E) := share G S (G.otherEnd x i)
    have first : (∑ j ∈ T, weight j) ≤ 1 := calc
      _ ≤ ∑ _j ∈ T, 1/(k:ℚ) := sum_le_sum (fun j hj => share_le G kp (fun _ => degreeT j hj))
      _ = _ := by
        change T.card = k at ct
        simp [ct, (by exact_mod_cast kp.ne' : (k : ℚ) ≠ 0)]
    have second : (∑ j ∈ I \ T, weight j) < 1 := calc
      _ ≤ ∑ _j ∈ I \ T, 1/(m:ℚ) :=
        sum_le_sum (fun j hj => share_le G mp (degreeRest j (mem_sdiff.mp hj).1))
      _ < _ := by
        simp only [sum_const,nsmul_eq_mul,mul_one_div,div_lt_one (by exact_mod_cast mp : (0:ℚ)<m)]
        exact_mod_cast (show (I \ T).card < m by omega)
    change (∑ e ∈ I, weight e) < 2
    rw [←sum_sdiff high]
    linarith
  · have eq : receives G S x = 0 := by
      apply sum_eq_zero
      intro i hi
      have inside : G.otherEnd x i ∈ S := by
        by_contra outside
        exact empty ⟨i,mem_filter.mpr ⟨hi,outside⟩⟩
      simp [share,inside]
    rw [eq]
    norm_num

theorem critical_order_bound {D : ℕ} (S : Finset V) (cover : VertexCover G S)
    (bound : ∀ v, G.degree v ≤ D) (bad : ¬G.Colorable D)
    (deletion : ∀ e, (G.onEdges (univ.erase e)).Colorable D) (positive : ∀ v, 0 < G.degree v) :
    Fintype.card V ≤ 3*S.card-1 := by
  have snon : S.Nonempty := by
    by_contra empty
    have absent (e : E) : False := by
      rcases cover e with h | h <;> exact empty ⟨_,h⟩
    exact bad ⟨fun e => (absent e).elim,fun {v e _} _ _ _ => (absent e).elim⟩
  have total : (∑ x ∈ S, receives G S x) = ((univ \ S).card : ℚ) := by
    rw [←all_received G S positive]
    exact sum_subset (subset_univ _) (fun x _ hx => zero_outside G S cover hx)
  have strict : (∑ x ∈ S, receives G S x) < ∑ _x ∈ S, (2:ℚ) :=
    sum_lt_sum_of_nonempty snon (fun v _ => receive_lt_two G S bound bad deletion positive v)
  rw [total,card_sdiff_of_subset (subset_univ _),card_univ] at strict
  simp only [sum_const,nsmul_eq_mul] at strict
  have h : Fintype.card V - S.card < S.card*2 := by exact_mod_cast strict
  have := S.card_le_univ
  omega

end Overfull.V69.Cover
