import Overfull.V64GeneralClassSixCover

/-! The added Petersen matching classes and the residual double cover
restrict to the original graph inside a regular completion. -/

namespace Overfull.V64

open Finset PetersenWeights
open scoped Classical

variable {V E W F : Type*} [Fintype E] [Fintype F] {G : Multigraph V E} {H : Multigraph W F}

theorem MatchingPackingData.restrict_classes {D : ℕ} (p : MatchingPackingData H D)
    (j : E ↪ F) (i : V → W) (inc : ∀ v e, G.Incident v e → H.Incident (i v) (j e)) :
    ∃ (R : Finset E) (M : Fin (D-3) → Finset E), G.PartitionsComplement R M ∧ (G.onEdges R).MatchingCover 2 6 := by
  classical
  let pull (S : Finset F) := univ.filter (fun e => j e ∈ S)
  have mem (S : Finset F) (e : E) : e ∈ pull S ↔ j e ∈ S := by simp [pull]
  have pullMatch {S : Finset F} (h : H.IsMatching S) : G.IsMatching (pull S) :=
    fun {v e f} he hf ae af => j.injective (h ((mem _ _).mp he) ((mem _ _).mp hf) (inc _ _ ae) (inc _ _ af))
  have pullDisj {S T : Finset F} (h : Disjoint S T) : Disjoint (pull S) (pull T) :=
    disjoint_left.mpr fun e he hf => disjoint_left.mp h ((mem _ e).mp he) ((mem _ e).mp hf)
  let ν := (Fintype.equivFinOfCardEq p.card_extraIndex).symm
  let R := pull p.residual
  let M (k : Fin (D-3)) := pull (p.indexedExtra (ν k))
  have no (u : p.ExtraIndex) : Disjoint p.residual (p.indexedExtra u) := by
    apply disjoint_left.mpr
    intro e he hf
    exact Option.some_ne_none _ ((p.mem_extraSet.mp hf).symm.trans (p.mem_residual.mp he))
  refine ⟨R,M,⟨fun k => pullMatch (p.extra_perfect (ν k).2.isLt).1,
    fun k l ne => pullDisj (p.indexedExtra_disjoint fun eq => ne (ν.injective eq)),fun k => pullDisj (no (ν k)),?_⟩,?_⟩
  · intro e
    cases h : p.label (j e) with
    | none => exact Or.inl ((mem _ e).mpr (p.mem_residual.mpr h))
    | some x =>
      obtain ⟨a,k⟩ := x
      let u : p.ExtraIndex := ⟨a,⟨k,p.range _ _ _ h⟩⟩
      refine Or.inr ⟨ν.symm u,(mem _ e).mpr ?_⟩
      rw [ν.apply_symm_apply]
      exact p.mem_extraSet.mpr h
  · let jj (e : R) : p.residual := ⟨j e.val,(mem _ _).mp e.property⟩
    obtain ⟨rows,perfect,twice⟩ := p.residual_cover
    let C (k : Fin 6) := univ.filter (fun e : R => jj e ∈ rows k)
    have iff (k : Fin 6) (e : R) : e ∈ C k ↔ jj e ∈ rows k := by simp [C]
    refine ⟨C,?_,?_⟩
    · intro k v e f he hf ae af
      have eq := (perfect k).1 ((iff k e).mp he) ((iff k f).mp hf)
        (show (H.onEdges p.residual).Incident (i v) (jj e) from inc _ _ ae)
        (show (H.onEdges p.residual).Incident (i v) (jj f) from inc _ _ af)
      exact Subtype.ext (j.injective (congrArg Subtype.val eq))
    · intro e
      convert twice (jj e) using 1
      congr 1
      ext k
      simp only [mem_filter,mem_univ,true_and,iff]

theorem Multigraph.InducedAt.restrict_packing {D : ℕ} {Y : Finset W} (induced : G.InducedAt H Y)
    (p : MatchingPackingData H D) (bad : ¬ G.Colorable D) :
    ∃ (R : Finset E) (M : Fin (D-3) → Finset E), G.PartitionsComplement R M ∧
      (G.onEdges R).Feasible 3 ∧ (G.onEdges R).chromaticIndex = 4 ∧ (G.onEdges R).MatchingCover 2 6 := by
  obtain ⟨i,j,eq⟩ := induced
  let k : E ↪ F := j.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have transport (v : V) (e : E) (h : G.Incident v e) : H.Incident (i v).val (k e) := by
    have read := (G.reindex_incident i j v e).mpr h
    rw [eq] at read
    exact (H.incident_inducedOn_iff _ _).mp read
  obtain ⟨R,M,part,cover⟩ := p.restrict_classes k (fun v => (i v).val) transport
  have size := p.degree_eq
  have both := Multigraph.cubic_remainder_of_six_cover (by omega : 3 ≤ D) bad part cover
  exact ⟨R,M,part,both.1,both.2,cover⟩

end Overfull.V64
