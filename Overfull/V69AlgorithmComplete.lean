import Overfull.V69AlgorithmFixedWork
import Overfull.V69AlgorithmCertificateWork

/-! Theorem 13.1 on binary multiplicity inputs. One uniform polynomial-time
cut machine serves all orders, density ranges and parameters. Work is
charged by the complete query trace and the local scan and arithmetic model.
The constructive clause uses the matching-run solver of Theorem 13.5. -/

namespace Overfull.V69.Algorithm

open Finset Overfull.V64 Overfull.V64.Multigraph

/-- All conclusions of Theorem 13.1 with the algorithms, output
specifications, query counts and fixed-polynomial or parameter bounds. -/
theorem algorithms (cuts : CitedCutAlgorithms) (edmonds : EdmondsMatchingPolytopeTheorem)
    (eight : PlantholtEight) (nine : PlantholtTipnisNine) (ten : PlantholtTipnisTen)
    (goldberg : GoldbergSeymourTheorem) {c : ℝ} (cp : 0<c) (c1 : c<1) :
    ∃ (P : CutPrograms) (M : CutMachine P) (N k R T C e B d K h : ℕ), P.Valid ∧
    ∀ {n r : ℕ} {E : Type} [Fintype E] {G : Multigraph (Fin n) E}
      (μ : Sym2 (Fin n) → ℕ), (∀ p, μ p = (G.bundle p).card) → ∀ hr : 0<r,
      let D := G.maxDegree
      let S := inputLength μ r
      0<D → G.MultiplicityLE r →
      ((r:ℝ)*n ≤ (5-c)*D →
        densityChromatic N μ r (P.odd μ) (P.rooted μ D) = G.chromaticIndex ∧
        (generalTrace P N μ).card ≤ (totalEdges μ).size+64*n^3 ∧
        generalWork M N μ r ≤ fixedCoefficient (1+denseCoefficient N) (orderCost (max N 9)) C*S^(max 60 (10+e)) ∧
        ∀ X : Fin 4 → Finset (Fin n), G.Feasible D → G.TightFamily D X →
          let W := outside X
          let F := numberedBlocks X W
          contractionWork μ D r k X ≤ K*S^h ∧
          (∃ π : Fin n → Fin (4+W.card), ∀ i, vertexFiber π i = F i) ∧
          ∀ π : Fin n → Fin (4+W.card), (∀ i, vertexFiber π i = F i) →
            ((contractionColor μ D r k X).isSome ↔ (G.contract π).Colorable D) ∧
            ∀ L, contractionColor μ D r k X = some L →
              QuotientColor.Certificate (G.contract π) (blockTable μ F) D L ∧ L.length ≤ QuotientColor.outputBound (4+W.card) 4 k) ∧
      (R ≤ n → G.Regular D → Even n → (r:ℝ)*n ≤ (6-c)*D → ∀ v : Fin n,
        RegularAlgorithm.Correct G D (RegularAlgorithm.regularDecision μ D v (P.ordinary μ)) ∧
        (regularTrace P μ D v).card ≤ 64*n^3 ∧
        regularWork M μ D r v ≤ fixedCoefficient regularCoefficient labelingBudget C*S^(max 60 (10+e))) ∧
      ((parameterDecision T μ D r (P.odd μ) (P.rooted μ D) = true ↔ G.Colorable D) ∧
        decisionWork M T μ D r ≤ workCoefficient B T (n-4*evenOrder D r hr)*S^(max 30 (8+d))) ∧
      ((∀ L R, ((CutRequest.ordinary μ L R).encode).length ≤ 5*S+6) ∧
       (∀ L R, ((CutRequest.rooted μ D L R).encode).length ≤ 5*S+6) ∧
       ∀ j, ((CutRequest.odd μ (totalEdges μ-j)).encode).length ≤ 5*S+6) := by
  obtain ⟨P,valid⟩ := cuts
  obtain ⟨M⟩ := valid.machine
  obtain ⟨N,high,decideGeneral⟩ := densityDecision_correct edmonds eight nine ten cp c1
  obtain ⟨T,threshold,decideParam⟩ := densityDecision_correct edmonds eight nine ten (c := 1/2) (by norm_num) (by norm_num)
  obtain ⟨R,_,decideRegular⟩ := RegularAlgorithm.regular_algorithm edmonds ten cp c1
  obtain ⟨k,construct⟩ := contractionColor_correct cp
  obtain ⟨K,h,construction⟩ := contraction_work_bound k
  obtain ⟨C,e,fixed⟩ := fixed_work_bounds M valid
  obtain ⟨B,d,parameter⟩ := parameter_work_bound valid M
  refine ⟨P,M,N,k,R,T,C,e,B,d,K,h,valid,?_⟩
  intro n r E _ G μ weights hr D S pos cap
  have order : 0<n := by
    by_contra! h
    obtain rfl : n=0 := by omega
    change 0<G.maxDegree at pos
    simp [Multigraph.maxDegree] at pos
  have odd (b : ℕ) (_ : D ≤ b) := valid.odd μ b order
  obtain ⟨gen,reg⟩ := fixed μ weights pos cap
  refine ⟨?_,?_,⟨parameterDecision_iff weights decideParam hr cap pos odd (valid.rooted μ D),
    parameter μ weights threshold hr pos cap⟩,?_⟩
  · intro dense
    have dpos : 0<(D:ℝ) := by exact_mod_cast pos
    have strict : r*n<5*D := by
      have h : (r:ℝ)*n < 5*D := by nlinarith only [dense,mul_pos cp dpos]
      exact_mod_cast h
    refine ⟨densityChromatic_eq weights decideGeneral hr cap odd goldberg pos dense (valid.rooted μ D),
      generalTrace_budget weights P valid rfl pos cap high strict,gen N high strict,?_⟩
    intro X feasible family W F
    exact ⟨construction μ weights cp hr pos feasible cap dense X family,construct μ weights X family hr pos feasible cap dense⟩
  · intro large regular even dense v
    obtain ⟨correct,calls,tuples,_⟩ := decideRegular G μ weights v _ (valid.ordinary μ) large pos hr regular cap even dense
    exact ⟨correct,(regularTrace_card P μ D v).trans_le calls,reg v calls tuples⟩
  · simpa only [maximumDegree_eq weights] using query_sizes μ r

end Overfull.V69.Algorithm
