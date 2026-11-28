import Overfull.PaletteTips
import Overfull.PaletteResidual

namespace Overfull.PalettePacking
open Finset SimpleGraph PhysicalPieces Reserve
open scoped Classical

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Finset C)

omit [DecidableEq V] [DecidableEq C] in
theorem degree_old (v : V) : (host G P).degree (.inl v)=G.degree v+(P v).card := by
  rw [← (host G P).card_neighborFinset_eq_degree,← G.card_neighborFinset_eq_degree]
  have eq : (host G P).neighborFinset (.inl v)=(G.neighborFinset v).disjSum (P v) := by
    ext w
    rw [(host G P).mem_neighborFinset]
    cases w <;> simp [host,hostAdj,mem_neighborFinset]
  rw [eq,card_disjSum]

omit [DecidableRel G.Adj] in
theorem degree_color (c : C) :
    (host G P).degree (.inr c)=(univ.filter (fun v => c∈P v)).card := by
  rw [← (host G P).card_neighborFinset_eq_degree]
  have eq : (host G P).neighborFinset (.inr c)=(univ.filter (fun v => c∈P v)).image Sum.inl := by
    ext w
    rw [(host G P).mem_neighborFinset]
    cases w <;> simp [host,hostAdj]
  rw [eq,card_image_of_injective _ Sum.inl_injective]

theorem host_edges_ge : G.edgeFinset.card ≤ (host G P).edgeFinset.card := by
  let embed : Sym2 V → Sym2 (V ⊕ C) := Sym2.map Sum.inl
  have sub : G.edgeFinset.image embed ⊆ (host G P).edgeFinset := by
    intro g hg
    obtain ⟨e,he,rfl⟩ := mem_image.mp hg
    obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective e
    exact (host G P).mem_edgeFinset.mpr ((host G P).mem_edgeSet.mpr (G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)))
  have hi : Function.Injective embed := Sym2.map.injective Sum.inl_injective
  simpa [card_image_of_injective _ hi] using card_le_card sub

/-- Quadratic lower bound for the edge count used by weighted packing. It
also applies to a residual graph with unequal bipartite shores. -/
theorem dense_edges {m : ℕ} {b : ℝ} (hb : 0≤b) (order : m≤Fintype.card V)
    (deg : ∀ v, b*m≤(G.degree v:ℝ)) : b*(m:ℝ)^2/2 ≤ (host G P).edgeFinset.card := by
  have sum := G.sum_degrees_eq_twice_card_edges
  have hr : (∑ v, (G.degree v:ℝ))=2*(G.edgeFinset.card:ℝ) := by exact_mod_cast sum
  have lower := sum_le_sum (s:=univ) (f:=fun _ : V => b*(m:ℝ)) (fun v _ => deg v)
  rw [sum_const,card_univ,nsmul_eq_mul,hr] at lower
  have mo : (m:ℝ) ≤ Fintype.card V := by exact_mod_cast order
  have h := mul_le_mul_of_nonneg_right mo (mul_nonneg hb (Nat.cast_nonneg m))
  have h' : (G.edgeFinset.card:ℝ)≤(host G P).edgeFinset.card := by exact_mod_cast host_edges_ge G P
  nlinarith only [lower,h,h']

/-- Degree and palette bounds on the original graph supply the input
order, degree and tip counts of the probabilistic reserve theorem. -/
theorem reserve_input (m t s : ℕ) (order : Fintype.card V≤2*m)
    (colors : Fintype.card C≤2*m) (sizes : ∀ v, (P v).card=G.degree v)
    (maxdeg : ∀ v, G.degree v≤m) (low : ∀ v, s+t≤G.degree v)
    (palette : s+2*t≤Fintype.card C) (row : ∀ v, (P v)ᶜ.card≤t)
    (column : ∀ c, (univ.filter (fun v => c∉P v)).card≤t) :
    Fintype.card (V ⊕ C)≤4*m ∧ (∀ v, (host G P).degree v≤2*m) ∧
    ∀ e∈(host G P).edgeFinset, s≤(tips G P e).card := by
  refine ⟨by rw [Fintype.card_sum]; omega,?_,many_tips G P t s palette low row column⟩
  rintro (v|c)
  · rw [degree_old,sizes]
    have := maxdeg v
    omega
  · rw [degree_color]
    exact (card_le_univ _).trans order

end Overfull.PalettePacking
