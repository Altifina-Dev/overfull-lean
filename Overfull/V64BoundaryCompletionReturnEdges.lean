import Overfull.V64GreedyExtension
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Returning the edges set aside, in the completion of the proof of
Theorem 4.1 (TeX lines 2625–2643). The crossing edges of the detached graph
`J*` are already colored. First the internal edges outside the large links
receive selected colors greedily, then the edges from `U` to private ends
receive the colors still missing at their end in `U`, and finally the edges
set aside when labels were combined are colored greedily with all colors.
Partial colorings are total functions that are proper on a set of copies, as
in `Overfull.V64GreedyExtension`. -/

namespace Overfull.V64

open Finset
open scoped Classical

namespace Multigraph

variable {W E : Type*} (Js : Multigraph W E)

/-- The copies of a set at a vertex are at most the degree. -/
theorem card_filter_incident_le [Fintype E] (F : Finset E) (w : W) :
    (F.filter (Js.Incident w)).card ≤ Js.degree w :=
  card_le_card fun _ he => Js.mem_incidentEdges.mpr (mem_filter.mp he).2

/-- **Returning the internal edges outside the large links** (TeX lines
2625–2633). "Return the internal edges set aside after assigning `U`, first
coloring those outside the large links with selected colors. At the two ends
at most `2d` selected colors have been used on crossings. At an end in `U`,
at most `41aΔ` incident edges lie outside large links; at an end outside `U`,
the entire degree is at most `aΔ ≤ 41aΔ`. Thus earlier internal edges can
exclude at most `2·41aΔ = 82aΔ` further colors. Equation (4.4) leaves an
available color."

`X` is the set of colored crossing copies, `I₁` the set of internal copies
outside the large links, and `Sel` the set of selected colors, at least `s`
in number. The hypothesis `selectedDegree` holds because all selected
crossing edges lie in a graph of maximum degree `d`, and `reserve` is the
third inequality of (4.4). -/
theorem return_internal_selected {D : ℕ} (X I₁ : Finset E) (disjoint : Disjoint X I₁)
    (c : E → Fin D) (proper : Js.ProperOn X c) (Sel : Finset (Fin D)) (d s : ℕ) {a : ℝ}
    (ha : 0 ≤ a)
    (selectedDegree : ∀ w, ((X.filter fun e => c e ∈ Sel).filter (Js.Incident w)).card ≤ d)
    (internalDegree : ∀ e ∈ I₁, ∀ w, Js.Incident w e →
      ((I₁.filter (Js.Incident w)).card : ℝ) ≤ 41 * a * D)
    (enough : s ≤ Sel.card) (reserve : 2 * (d : ℝ) + 82 * a * D < s) :
    ∃ c' : E → Fin D, Js.ProperOn (X ∪ I₁) c' ∧ (∀ e ∈ X, c' e = c e) ∧
      ∀ e ∈ I₁, c' e ∈ Sel := by
  have aD : 0 ≤ a * D := mul_nonneg ha (Nat.cast_nonneg D)
  have sPos : 0 < s := by
    have h : (0 : ℝ) < s := by
      have dNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    exact_mod_cast h
  obtain ⟨n,hn⟩ : ∃ n, n = Sel.card := ⟨_,rfl⟩
  have nPos : 0 < n := by omega
  obtain ⟨enc⟩ : Nonempty (Sel ≃ Fin n) := ⟨hn ▸ Sel.equivFin⟩
  obtain ⟨F,hF⟩ : ∃ F : Finset E, F = X.filter fun e => c e ∈ Sel := ⟨_,rfl⟩
  have memF (e : E) : e ∈ F ↔ e ∈ X ∧ c e ∈ Sel := by
    rw [hF,mem_filter]
  obtain ⟨c₀,hc₀⟩ : ∃ c₀ : E → Fin n,
      c₀ = fun e => if h : c e ∈ Sel then enc ⟨c e,h⟩ else ⟨0,nPos⟩ := ⟨_,rfl⟩
  have c₀Eq (e : E) (h : c e ∈ Sel) : c₀ e = enc ⟨c e,h⟩ := by
    simp only [hc₀,dite_eq_left h]
  have proper₀ : Js.ProperOn F c₀ := by
    intro w e f he hf ie i same
    obtain ⟨eX,eS⟩ := (memF e).mp he
    obtain ⟨fX,fS⟩ := (memF f).mp hf
    rw [c₀Eq e eS,c₀Eq f fS] at same
    exact proper eX fX ie i (congrArg Subtype.val (enc.injective same))
  have room : ∀ e ∈ (F ∪ I₁) \ F, ((F ∪ I₁).filter (Js.Incident (Js.ends e).1)).card +
      ((F ∪ I₁).filter (Js.Incident (Js.ends e).2)).card ≤ n + 1 := by
    intro e he
    have eI : e ∈ I₁ := by
      obtain ⟨eU,eF⟩ := mem_sdiff.mp he
      exact (mem_union.mp eU).resolve_left eF
    have atEnd (w : W) : ((F ∪ I₁).filter (Js.Incident w)).card ≤
        d + (I₁.filter (Js.Incident w)).card := by
      rw [filter_union]
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      rw [hF]
      exact selectedDegree w
    have i1 := internalDegree e eI (Js.ends e).1 (Or.inl rfl)
    have i2 := internalDegree e eI (Js.ends e).2 (Or.inr rfl)
    have e1 := atEnd (Js.ends e).1
    have e2 := atEnd (Js.ends e).2
    have real : ((((F ∪ I₁).filter (Js.Incident (Js.ends e).1)).card +
        ((F ∪ I₁).filter (Js.Incident (Js.ends e).2)).card : ℕ) : ℝ) < s := by
      have c1 : ((((F ∪ I₁).filter (Js.Incident (Js.ends e).1)).card : ℕ) : ℝ) ≤
          d + ((I₁.filter (Js.Incident (Js.ends e).1)).card : ℝ) := by exact_mod_cast e1
      have c2 : ((((F ∪ I₁).filter (Js.Incident (Js.ends e).2)).card : ℕ) : ℝ) ≤
          d + ((I₁.filter (Js.Incident (Js.ends e).2)).card : ℝ) := by exact_mod_cast e2
      push_cast
      linarith
    have nat : ((F ∪ I₁).filter (Js.Incident (Js.ends e).1)).card +
        ((F ∪ I₁).filter (Js.Incident (Js.ends e).2)).card < s := by exact_mod_cast real
    omega
  obtain ⟨c₁,proper₁,agree₁⟩ := Js.greedy_extension subset_union_left c₀ proper₀ room
  obtain ⟨c',hc'⟩ : ∃ c' : E → Fin D,
      c' = fun e => if e ∈ I₁ then (enc.symm (c₁ e)).val else c e := ⟨_,rfl⟩
  have onI (e : E) (h : e ∈ I₁) : c' e = (enc.symm (c₁ e)).val := by
    simp only [hc',ite_eq_left h]
  have offI (e : E) (h : e ∉ I₁) : c' e = c e := by
    simp only [hc',ite_eq_right h]
  have notI (e : E) (h : e ∈ X) : e ∉ I₁ := fun eI => disjoint_left.mp disjoint h eI
  -- a crossing copy with the color of an internal copy is a selected copy
  have clash (e f : E) (eI : e ∈ I₁) (fX : f ∈ X) (same : c' e = c' f) : c₁ e = c₁ f := by
    rw [onI e eI,offI f (notI f fX)] at same
    have fS : c f ∈ Sel := by
      rw [← same]
      exact (enc.symm (c₁ e)).property
    have fF : f ∈ F := (memF f).mpr ⟨fX,fS⟩
    rw [agree₁ f fF,c₀Eq f fS]
    have eq : enc.symm (c₁ e) = ⟨c f,fS⟩ := Subtype.ext same
    rw [← eq,Equiv.apply_symm_apply]
  refine ⟨c',?_,fun e eX => offI e (notI e eX),fun e eI => ?_⟩
  · intro w e f he hf ie i same
    by_cases eI : e ∈ I₁
    · by_cases fI : f ∈ I₁
      · rw [onI e eI,onI f fI] at same
        exact proper₁ (mem_union_right _ eI) (mem_union_right _ fI) ie i
          (enc.symm.injective (Subtype.ext same))
      · have fX : f ∈ X := (mem_union.mp hf).resolve_right fI
        have fF : f ∈ F := by
          refine (memF f).mpr ⟨fX,?_⟩
          rw [← offI f fI,← same,onI e eI]
          exact (enc.symm (c₁ e)).property
        exact proper₁ (mem_union_right _ eI) (mem_union_left _ fF) ie i (clash e f eI fX same)
    · have eX : e ∈ X := (mem_union.mp he).resolve_right eI
      by_cases fI : f ∈ I₁
      · have eF : e ∈ F := by
          refine (memF e).mpr ⟨eX,?_⟩
          rw [← offI e eI,same,onI f fI]
          exact (enc.symm (c₁ f)).property
        exact proper₁ (mem_union_left _ eF) (mem_union_right _ fI) ie i
          (clash f e fI eX same.symm).symm
      · have fX : f ∈ X := (mem_union.mp hf).resolve_right fI
        rw [offI e eI,offI f fI] at same
        exact proper eX fX ie i same
  · rw [onI e eI]
    exact (enc.symm (c₁ e)).property

/-- **Returning the edges from `U` to private ends** (TeX lines 2633–2635).
"Each remaining internal edge joins `U` to a private end. At each `u ∈ U` use
the colors of `[Δ]` it still misses, one per remaining edge, possible since
its degree is `Δ`." A private end has degree one. -/
theorem return_private_ends [Fintype E] {D : ℕ} (F I₂ : Finset E) (c : E → Fin D)
    (proper : Js.ProperOn F c)
    (ends : ∀ e ∈ I₂, ∃ u x, Js.Joins u x e ∧ Js.degree u ≤ D ∧ Js.degree x ≤ 1) :
    ∃ c' : E → Fin D, Js.ProperOn (F ∪ I₂) c' ∧ ∀ e ∈ F, c' e = c e := by
  apply Js.greedy_extension subset_union_left c proper
  intro e he
  have eI : e ∈ I₂ := by
    obtain ⟨eU,eF⟩ := mem_sdiff.mp he
    exact (mem_union.mp eU).resolve_left eF
  obtain ⟨u,x,joins,du,dx⟩ := ends e eI
  have b1 := Js.card_filter_incident_le (F ∪ I₂) (Js.ends e).1
  have b2 := Js.card_filter_incident_le (F ∪ I₂) (Js.ends e).2
  rcases joins with h | h
  · have e1 : (Js.ends e).1 = u := congrArg Prod.fst h
    have e2 : (Js.ends e).2 = x := congrArg Prod.snd h
    rw [e1] at b1 ⊢
    rw [e2] at b2 ⊢
    omega
  · have e1 : (Js.ends e).1 = x := congrArg Prod.fst h
    have e2 : (Js.ends e).2 = u := congrArg Prod.snd h
    rw [e1] at b1 ⊢
    rw [e2] at b2 ⊢
    omega

/-- **Restoring the edges set aside when labels were combined** (TeX lines
2639–2642). "Both ends lie outside `U` and have degree at most `aΔ`, so at
most `2aΔ < Δ` colors are excluded and greedy coloring is possible." -/
theorem return_combined [Fintype E] {D : ℕ} {a : ℝ} (F I₃ : Finset E) (c : E → Fin D)
    (proper : Js.ProperOn F c)
    (lowDegree : ∀ e ∈ I₃, ∀ w, Js.Incident w e → (Js.degree w : ℝ) ≤ a * D)
    (small : 2 * a * D < D) :
    ∃ c' : E → Fin D, Js.ProperOn (F ∪ I₃) c' ∧ ∀ e ∈ F, c' e = c e := by
  apply Js.greedy_extension subset_union_left c proper
  intro e he
  have eI : e ∈ I₃ := by
    obtain ⟨eU,eF⟩ := mem_sdiff.mp he
    exact (mem_union.mp eU).resolve_left eF
  have d1 := lowDegree e eI (Js.ends e).1 (Or.inl rfl)
  have d2 := lowDegree e eI (Js.ends e).2 (Or.inr rfl)
  have b1 : ((((F ∪ I₃).filter (Js.Incident (Js.ends e).1)).card : ℕ) : ℝ) ≤
      Js.degree (Js.ends e).1 := by
    exact_mod_cast Js.card_filter_incident_le (F ∪ I₃) (Js.ends e).1
  have b2 : ((((F ∪ I₃).filter (Js.Incident (Js.ends e).2)).card : ℕ) : ℝ) ≤
      Js.degree (Js.ends e).2 := by
    exact_mod_cast Js.card_filter_incident_le (F ∪ I₃) (Js.ends e).2
  have real : ((((F ∪ I₃).filter (Js.Incident (Js.ends e).1)).card +
      ((F ∪ I₃).filter (Js.Incident (Js.ends e).2)).card : ℕ) : ℝ) < D := by
    push_cast
    linarith
  have nat : ((F ∪ I₃).filter (Js.Incident (Js.ends e).1)).card +
      ((F ∪ I₃).filter (Js.Incident (Js.ends e).2)).card < D := by exact_mod_cast real
  omega

/-- Returned edges with both ends in one set do not change the coverage
parity of the set: "Both ends of each such edge have the same combined label,
so this coverage parity is unchanged" (TeX lines 2642–2643). -/
theorem extension_parity [Fintype W] {C : Type*} {F F' : Finset E} (sub : F ⊆ F')
    (c c' : E → C) (agree : ∀ e ∈ F, c' e = c e) (proper' : Js.ProperOn F' c') (a : C)
    (S : Finset W)
    (inner : ∀ e ∈ F' \ F, ((Js.ends e).1 ∈ S ∨ (Js.ends e).2 ∈ S) →
      ((Js.ends e).1 ∈ S ∧ (Js.ends e).2 ∈ S)) :
    (Js.coveredIn F' c' a S).card % 2 = (Js.coveredIn F c a S).card % 2 := by
  have same : Js.coveredIn F c' a S = Js.coveredIn F c a S := by
    ext w
    rw [Js.mem_coveredIn,Js.mem_coveredIn]
    constructor
    · rintro ⟨wS,f,fF,inc,cf⟩
      exact ⟨wS,f,fF,inc,(agree f fF).symm.trans cf⟩
    · rintro ⟨wS,f,fF,inc,cf⟩
      exact ⟨wS,f,fF,inc,(agree f fF).trans cf⟩
  rw [← same]
  exact Js.coveredIn_parity sub c' proper' a S inner

/-- Removing covered vertices from a set: "Remove `U` from the assigned sets.
Since every color covers `U`, for each component `D` of `Q₀`, each color now
has coverage parity `∑_{i ∈ V(D)} |V_i|` on its combined label" (TeX lines
2636–2638). -/
theorem coveredIn_remove [Fintype W] {C : Type*} (F : Finset E) (c : E → C) (a : C)
    (S U : Finset W) (sub : U ⊆ S) (covered : ∀ u ∈ U, ∃ f ∈ F, Js.Incident u f ∧ c f = a) :
    (Js.coveredIn F c a S).card = (Js.coveredIn F c a (S \ U)).card + U.card := by
  have split : Js.coveredIn F c a S = Js.coveredIn F c a (S \ U) ∪ U := by
    ext w
    rw [mem_union,Js.mem_coveredIn,Js.mem_coveredIn,mem_sdiff]
    constructor
    · rintro ⟨wS,h⟩
      by_cases wU : w ∈ U
      · exact Or.inr wU
      · exact Or.inl ⟨⟨wS,wU⟩,h⟩
    · rintro (⟨⟨wS,_⟩,h⟩ | wU)
      · exact ⟨wS,h⟩
      · exact ⟨sub wU,covered w wU⟩
  have apart : Disjoint (Js.coveredIn F c a (S \ U)) U := by
    rw [disjoint_left]
    intro w hw wU
    exact (mem_sdiff.mp (Js.mem_coveredIn.mp hw).1).2 wU
  rw [split,card_union_of_disjoint apart]

end Multigraph

end Overfull.V64
