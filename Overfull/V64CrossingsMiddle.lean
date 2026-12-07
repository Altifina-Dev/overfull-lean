import Overfull.V64CrossingsThresholds

/-! The middle part of the proof of Theorem 4.1 in one statement (TeX lines
2198–2429): from the situation at the end of the subsection on the matching
distribution to the partial coloring of the crossing edges. The setting is
abstract. The multigraph `G` stands for the detached graph `J*` with its
initial assignment `lab` to at most five labels, `U₁ ⊆ U` are sets of
vertices with the two estimates (4.3), every vertex outside `U` has
crossing degree at most `aΔ`, all degrees are at most `Δ`, at most `r`
edges join two vertices, and the sampled matchings have edge probability
`1/Δ`. The constants `aMax > 0` and `ratioMin` are absolute. -/

namespace Overfull.V64.Crossings

open Finset
open scoped Classical

variable {V E L ι : Type*}

/-- The selection of `W` and `ℬ`, the move of the named vertices and the
partial coloring of the crossing edges (lines 2198–2429). For `a ≤ aMax`
and `Δ ≥ ratioMin · r` there is a list `ℬ` with the outcome `Selection` of
the selection procedure such that, for the final assignment `moved lab ℬ`,
the set `W = stageW …` and `β = stageBeta …`: samples of total probability
at least `0.49β` have no crossing edge incident with `W`; the final
crossing degree outside `W` is at most `δΔ`; and the crossing edges have a
partial coloring `CrossingColoring`. The hypothesis `hpar` is the
conclusion of lines 2273–2282 for every list of pairs that names vertices
of `U₁` only: the crossing restriction of every sampled matching has parity
`p_j` at `j` in the assignment obtained by the move; it is proved by
`crossCount_sample`. -/
theorem middle_part [Fintype V] [Fintype E] [Fintype L] [Fintype ι] {G : Multigraph V E}
    {D r : ℕ} {M : ι → Finset E} {p : ι → ℝ} (hS : Sampled G D M p)
    (hr : G.MultiplicityLE r) (rpos : 0 < r) (hD : ratioMin * r ≤ D) (lab : V → L)
    (hL : Fintype.card L ≤ 5) (U U₁ : Finset V) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ aMax)
    (h43 : ∑ u ∈ U₁, (crossingDegree G lab u : ℝ) ≤ 120000 * D)
    (hlight : ∀ u ∈ U \ U₁, (crossingDegree G lab u : ℝ) ≤ 10001 * a * D)
    (hout : ∀ v ∉ U, (crossingDegree G lab v : ℝ) ≤ a * D) (hdeg : ∀ v, G.degree v ≤ D)
    (pOf : Finset (V × L) → L → ℕ)
    (hpar : ∀ ℬ : Finset (V × L), (∀ z ∈ ℬ, z.1 ∈ U₁) →
      ∀ i j, crossCount G (moved lab ℬ) (M i) j % 2 = pOf ℬ j) :
    ∃ ℬ : Finset (V × L), Selection G lab U₁ D M p ℬ ∧
      49 / 100 * stageBeta G lab U₁ M p ℬ ≤
        mass p (clearSamples G (moved lab ℬ) (stageW G lab U₁ D M p ℬ) M) ∧
      (∀ v ∉ stageW G lab U₁ D M p ℬ, (crossingDegree G (moved lab ℬ) v : ℝ) ≤
        deltaOf (stageBeta G lab U₁ M p ℬ) * D) ∧
      ∃ (keep : ι → Finset E) (T₀ : Finset (Cat V L))
        (recOf : Fin D → Option (Finset (Cat V L))) (cls : Fin D → Finset E),
        CrossingColoring G (moved lab ℬ) (stageW G lab U₁ D M p ℬ) D
          (stageBeta G lab U₁ M p ℬ) a M p (pOf ℬ)
          (retained G (moved lab ℬ) (stageW G lab U₁ D M p ℬ) D r
            (thetaOf (stageBeta G lab U₁ M p ℬ)) (deltaOf (stageBeta G lab U₁ M p ℬ)) M)
          keep T₀ recOf cls := by
  obtain ⟨ℬ,h⟩ := exists_selection hS lab U₁ hL h43
  have hβ := h.beta_ge
  have hW := h.card_W_le_wMax hS h43
  obtain ⟨n1,n3,n4,n5,n6⟩ := thresholds rpos hD hβ hW
  obtain ⟨a1,a2⟩ := a_thresholds ha hβ
  have clear := h.mass_clear_ge hS hr n1
  have final : ∀ v ∉ stageW G lab U₁ D M p ℬ, (crossingDegree G (moved lab ℬ) v : ℝ) ≤
      deltaOf (stageBeta G lab U₁ M p ℬ) * D :=
    fun v hv => h.final_degree_le hr ha0 hlight hout a1 n3 hv
  refine ⟨ℬ,h,clear,final,?_⟩
  exact exists_crossing_coloring hS hr (moved lab ℬ) (stageW G lab U₁ D M p ℬ) hL h.beta_pos
    (h.beta_le_one hS) clear final
    (fun v => (crossingDegree_le_degree G (moved lab ℬ) v).trans (hdeg v)) (pOf ℬ)
    (hpar ℬ fun z hz => (h.named hz).1) n4 n5 n6 a2

end Overfull.V64.Crossings
