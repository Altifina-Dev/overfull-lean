import Overfull.SignedBalancing
import Overfull.RegularAssembly
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! Coverage identities for applying signed balancing to copies of the
ordinary and bipartite cores in Sections 2.2 and 2.3. -/

namespace Overfull.BalancePaletteCounts
open Finset SimpleGraph KempeSelection PaletteBounds
open scoped Classical

variable {V X L : Type*} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

theorem hit_iff_endpoint (f : G.lineGraph.Coloring (Fin d)) (v : V) (c : Fin d) :
    hit f v c ↔ v ∈ endpoints f c := by
  constructor
  · rintro ⟨e,he,hc⟩
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,hc⟩,Sym2.mem_toFinset.mpr he⟩
  · intro hv
    obtain ⟨e,hc,he⟩ := mem_biUnion.mp hv
    exact ⟨e,Sym2.mem_toFinset.mp he,(mem_filter.mp hc).2⟩

omit [Fintype X] [DecidableEq X] in
theorem covered_image (f : G.lineGraph.Coloring (Fin d)) (inc : X ↪ V) (S : Finset X) (c : Fin d) :
    ((S.map inc).filter (fun v => hit f v c)).card = covered f inc S c := by
  simp only [hit_iff_endpoint,filter_map,card_map,covered,Function.comp_apply]

omit [Fintype X] [DecidableEq X] in
theorem covered_degree_sum (f : G.lineGraph.Coloring (Fin d)) (inc : X ↪ V) (S : Finset X) :
    (∑ c, covered f inc S c) = ∑ x ∈ S, G.degree (inc x) := by
  unfold covered
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← card_filter]
  have eq : univ.filter (fun c : Fin d => inc x ∈ endpoints f c) = (missingColors G f (inc x))ᶜ := by
    ext c; simp [mem_endpoints]
  rw [eq,card_compl,Fintype.card_fin,card_missingColors]
  have bound : G.degree (inc x) ≤ d := by
    simpa only [card_incidenceSet_eq_degree,Fintype.card_fin] using
      Fintype.card_le_of_injective _ (incidentColor_injective _ f (inc x))
  omega

variable [DecidableEq L]

omit [Fintype X] [DecidableEq X] in
theorem score_of_side_images (f : G.lineGraph.Coloring (Fin d)) (inc : X ↪ V) (A B : Finset X)
    (lab : V → L) (l : L) (side : V → Bool)
    (pos : ∀ v, lab v=l ∧ side v=true ↔ v ∈ A.map inc)
    (neg : ∀ v, lab v=l ∧ side v=false ↔ v ∈ B.map inc) (c : Fin d) :
    partScore f c lab l side = (covered f inc A c : ℤ) - covered f inc B c := by
  rw [partScore_eq_cards,← covered_image,← covered_image]
  have pa : univ.filter (fun v => hit f v c ∧ lab v=l ∧ side v=true) =
      (A.map inc).filter (fun v => hit f v c) := by
    ext v
    simp only [mem_filter,mem_univ,true_and,pos,and_comm]
  have pb : univ.filter (fun v => hit f v c ∧ lab v=l ∧ side v=false) =
      (B.map inc).filter (fun v => hit f v c) := by
    ext v
    simp only [mem_filter,mem_univ,true_and,neg,and_comm]
  rw [pa,pb]

omit [Fintype X] [DecidableEq X] in
theorem score_of_image (f : G.lineGraph.Coloring (Fin d)) (inc : X ↪ V) (S : Finset X)
    (lab : V → L) (l : L) (loc : ∀ v, lab v=l ↔ v ∈ S.map inc) (c : Fin d) :
    partScore f c lab l (fun _ => true) = (covered f inc S c : ℤ) := by
  have eq := score_of_side_images f inc S ∅ lab l (fun _ => true)
    (fun v => by simpa using loc v) (fun v => by simp) c
  simpa [covered] using eq

theorem covered_partition (f : G.lineGraph.Coloring (Fin d)) (inc : X ↪ V) (A B : Finset X)
    (dis : Disjoint A B) (all : A ∪ B = univ) (c : Fin d) :
    covered f inc A c + covered f inc B c = covered f inc univ c := by
  unfold covered
  rw [← all,filter_union,card_union_of_disjoint (dis.mono (filter_subset ..) (filter_subset ..))]

end Overfull.BalancePaletteCounts
