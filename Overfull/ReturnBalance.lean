import Overfull.BalancePaletteCounts

/-! Application of signed balancing to the graph left after deletion of
one core from the even-order regular ambient graph, in Section 2.3. -/

namespace Overfull.RegularAssembly
open Finset SimpleGraph GeneralAssembly KempeSelection PaletteBounds BalancePaletteCounts
open scoped Classical

theorem return_balancing : ReturnBalancing := by
  intro n k d G _ J _ inc shape reg even fits colorable
  obtain ⟨f⟩ := colorable
  let X := vertices inc
  let U := Xᶜ
  let lab (v : Fin n) : Option Unit := if v ∈ X then some () else none
  have exceptional (v : Fin n) : lab v=none ↔ v ∈ U := by simp [lab,U]
  have loc (v : Fin n) : lab v=some () ↔ v ∈ (univ : Finset (Fin k)).map inc.toEmbedding := by
    simp [lab,X,vertices]
  have sat (v : Fin n) (outside : v ∈ U) (c : Fin d) : hit f v c := by
    apply (hit_iff_endpoint f v c).mpr
    apply (mem_endpoints f v c).mpr
    have h := card_missingColors _ f v
    rw [degree_outside inc (mem_compl.mp outside),reg v,tsub_self,card_eq_zero] at h
    simp [h]
  have sizes (c : Fin d) : covered f inc.toEmbedding univ c + (n-k) = 2*(colorClass f c).card := by
    have h := covered_of_saturated_complement f X c (fun v hv => (hit_iff_endpoint f v c).mp
      (sat v (mem_compl.mpr hv) c))
    have eq : covered f inc.toEmbedding univ c = covered f (Function.Embedding.refl _) X c := by
      unfold covered X vertices
      rw [filter_map,card_map]
      rfl
    rw [← eq] at h
    simpa [X,vertices] using h
  have plain (c : Fin d) := score_of_image f inc.toEmbedding univ lab (some ()) loc c
  have common (i : Unit) (a b : Fin d) :
      Even (partScore f a lab (some i) (fun _ => true) - partScore f b lab (some i) (fun _ => true)) := by
    cases i
    rw [plain,plain]
    have A := sizes a
    have B := sizes b
    exact ⟨((colorClass f a).card:ℤ)-(colorClass f b).card,by omega⟩
  cases shape with
  | ordinary =>
    obtain ⟨g,_,_,_,spread⟩ := manuscript_signed_balancing f U lab exceptional (fun _ => true) ∅
      (fun _ => 0) sat common (by simp) (by simp)
    exact ⟨g,fun a b => (spread a b).trans (by simp),trivial⟩
  | bipartite A B =>
    obtain ⟨dis,all,cross⟩ := fits
    let side (v : Fin n) := decide (v ∈ A.map inc.toEmbedding)
    have ha (v : Fin n) : lab v=some () ∧ side v=true ↔ v ∈ A.map inc.toEmbedding := by
      simp only [side,decide_eq_true_eq,loc,and_iff_right_iff_imp]
      intro hv
      exact (map_subset_map.mpr (subset_univ A)) hv
    have hb (v : Fin n) : lab v=some () ∧ side v=false ↔ v ∈ B.map inc.toEmbedding := by
      simp only [side,decide_eq_false_iff_not,loc]
      have union : A.map inc.toEmbedding ∪ B.map inc.toEmbedding = X := by
        rw [← map_union,all]; rfl
      have separate : Disjoint (A.map inc.toEmbedding) (B.map inc.toEmbedding) := by
        apply Finset.disjoint_left.mpr
        intro w hw hz
        obtain ⟨x,hx,rfl⟩ := mem_map.mp hw
        obtain ⟨y,hy,eq⟩ := mem_map.mp hz
        exact disjoint_left.mp dis hx (inc.injective eq ▸ hy)
      change v∈X ∧ v ∉ A.map inc.toEmbedding ↔ _
      rw [← union,mem_union]
      exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,fun a => disjoint_left.mp separate a h⟩⟩
    have score (g : (withoutCore inc).lineGraph.Coloring (Fin d)) (c : Fin d) :=
      score_of_side_images g inc.toEmbedding A B lab (some ()) side ha hb c
    let target : ℤ := (A.card:ℤ)-B.card
    have congruent (i : Unit) (c : Fin d) : Even (partScore f c lab (some i) side - target) := by
      cases i
      rw [score]
      have total := covered_partition f inc.toEmbedding A B dis all c
      have sum := sizes c
      have ksum : A.card+B.card=k := by rw [← card_union_of_disjoint dis,all,card_univ,Fintype.card_fin]
      have cap : k ≤ n := by simpa using Fintype.card_le_of_injective inc inc.injective
      unfold target
      exact ⟨(((covered f inc.toEmbedding A c:ℤ)-covered f inc.toEmbedding B c -
        ((A.card:ℤ)-B.card))/2), by omega⟩
    have count (T : Finset (Fin k)) :
        (∑ c, (covered f inc.toEmbedding T c:ℤ)) + (∑ x∈T,(J.degree x:ℤ)) = (T.card:ℤ)*d := by
      rw [← Nat.cast_sum,covered_degree_sum,Nat.cast_sum,← sum_add_distrib]
      calc
        _ = ∑ _x ∈ T, (d:ℤ) := by
          apply sum_congr rfl
          intro x _
          exact_mod_cast (degree_inside inc x).trans (reg (inc x))
        _ = _ := by simp
    have bip : J.IsBipartiteWith (↑A) (↑B) := ⟨Finset.disjoint_coe.mpr dis,fun {_ _} adj => cross _ _ adj⟩
    have same : (∑ v ∈ A,(J.degree v:ℤ)) = ∑ v ∈ B,(J.degree v:ℤ) := by
      exact_mod_cast isBipartiteWith_sum_degrees_eq bip
    have mean (i : Unit) : ∑ c, partScore f c lab (some i) side = (d:ℤ)*target := by
      cases i
      simp_rw [score]
      rw [sum_sub_distrib]
      unfold target
      nlinarith only [count A,count B,same]
    obtain ⟨g,_,_,exactAt,spread⟩ := manuscript_signed_balancing f U lab exceptional side univ
      (fun _ => target) sat common (fun i _ c => congruent i c) (fun i _ => mean i)
    exact ⟨g,fun a b => by simpa using spread a b,fun c => (score g c).symm.trans (exactAt () (mem_univ _) c)⟩

/-- The regular main reduction with the return-balancing premise discharged. -/
theorem regular_of_ambient_palette_exterior (cao : CaoChen) (ambient : AmbientBoundaryTheorem)
    (palette : PrescribedPaletteTheorem) (interior : SignedExteriorStep) : RegularCharacterization :=
  regular_of_ambient_palette_balancing cao ambient palette interior return_balancing

end Overfull.RegularAssembly
