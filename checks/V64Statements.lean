import Overfull.V64Main
import Overfull.V64SharpMain
import Overfull.V64SharpEndpointTheorem
import Overfull.V64FiveTight
import Overfull.V64FourOld
import Overfull.V64BoundaryAlternative
import Overfull.V69RegularFromStructure
import Overfull.V64GeneralClassStructure
import Overfull.V69LowCutCount
import Overfull.V69BoundedOrder
import Overfull.V69BoundedCover
import Overfull.V69SharpFiveCritical
import Overfull.V64CriticalCorollary
import Overfull.V69FourOldBounds
import Overfull.V69BoundedDifferences
import Overfull.V69RegularAlgorithm
import Overfull.V69QuotientColorTheorem
import Overfull.V69QuotientColorAlgorithmCost
import Overfull.V69AlgorithmPrimitives
import Overfull.V69AlgorithmComplete
import Overfull.V64CorePartCount

/-! Independent statement checks for Theorem 4.1, Theorem 6.1 and
Theorem 1.2 from the cited theorem of Edmonds on the perfect matching
polytope, for Theorem 1.1 from the cited theorems of Edmonds and of Plantholt
and Tipnis, for the two deductions from Theorem 1.4, for Theorem 6.1,
Theorem 1.2 and Theorem 1.1 as consequences of Theorem 4.1, and for both
unconditional sharpness constructions at the strict integer thresholds. In
the first four checks the theorem of Edmonds is written out as the
hypothesis. -/

open Overfull.V64

/- The parameter bound also holds when the vertex list and its nonzero
binary bundles are supplied as a sparse file. One fixed cut machine, one
function f, and one exponent apply at every order and multiplicity. -/
open Overfull.V69.Algorithm in
example (cuts : CitedCutAlgorithms) (edmonds : EdmondsMatchingPolytopeTheorem)
    (eight : PlantholtEight) (nine : PlantholtTipnisNine) (ten : PlantholtTipnisTen)
    (goldberg : GoldbergSeymourTheorem) :
    ∃ (P : CutPrograms) (M : CutMachine P) (T γ : ℕ) (f : ℕ → ℕ), P.Valid ∧
      ∀ {n r : ℕ} {E : Type} [Fintype E] {G : Multigraph (Fin n) E} (edges : SparseInput n),
        let μ := readPair edges
        let D := G.maxDegree
        (∀ p, μ p = (G.bundle p).card) → ∀ hr : 0<r, 0<D → G.MultiplicityLE r →
        ((parameterDecision T μ D r (P.odd μ) (P.rooted μ D) = true) ↔ G.Colorable D) ∧
        decisionWork M T μ D r ≤ f (n-4*evenOrder D r hr)*(sparseLength edges r+1)^γ := by
  obtain ⟨P,M,_,_,_,T,_,_,B,d,_,_,valid,all⟩ := algorithms cuts edmonds eight nine ten goldberg
    (c := 1/2) (by norm_num) (by norm_num)
  let e := max 30 (8+d)
  refine ⟨P,M,T,3*e,fun k => workCoefficient B T k*2^e,valid,?_⟩
  intro n r E _ G edges μ D weights hr pos cap
  obtain ⟨correct,cost⟩ := (all μ weights hr pos cap).2.2.1
  exact ⟨correct,sparse_power_bound edges r _ e _ cost⟩

/- The quotient solver uses one polynomial for every input with fixed
parameters. The degree bound and all pair multiplicities use binary encoding. -/
open Overfull.V69 Overfull.V69.QuotientColor in
example (h : ℕ) {c : ℝ} (pos : 0<c) : ∃ (k : ℕ) (P : Polynomial ℕ),
    ∀ {n : ℕ} {E : Type} [Fintype E] (G : Multigraph (Fin n) E) (edges : Algorithm.SparseInput n),
      let μ := Algorithm.readPair edges
      (∀ p, μ p = (G.bundle p).card) → ∀ A : Finset (Fin n), A.card≤h →
      ∀ D r : ℕ, 0<D → 0<r → G.maxDegree≤D → ((Aᶜ.card : ℕ):ℝ)≤(1-c)*D/r →
      (∀ u ∉ A, ∀ v ∉ A, u≠v → G.multiplicity u v≤r) →
      ((solve μ D r k A).isSome ↔ G.Colorable D) ∧
      Work.solverCharge μ D r k A ≤ P.eval (Work.binaryLength edges D r) := by
  obtain ⟨k,P,ok⟩ := Work.quotient_coloring_cost h pos
  refine ⟨k,P,?_⟩
  intro n E _ G edges μ weights A small D r hd hr deg outer cap
  obtain ⟨decide,_,bound⟩ := ok G edges weights A small D r hd hr deg outer cap
  exact ⟨decide,bound⟩

/- The attached v64 statement counts a true/false side twice precisely
when its core is bipartite, including at the four-part threshold. -/
open Finset in
open scoped Classical in
example (ξ : ℝ → ℝ → ℕ → ℝ) {c : ℝ} (cp : 0<c) (c1 : c<1)
    (pos : ∀ b ρ L, 0<b → b≤1 → 0<ρ → ρ≤1 → 3≤L → Odd L → 0<ξ b ρ L) :
    ∃ ε > (0:ℝ), ∃ T : Fin 20 → ℝ × ℝ × ℕ,
      (∀ j, 0<(T j).1 ∧ (T j).1≤1 ∧ 0<(T j).2.1 ∧ (T j).2.1≤1 ∧ 3≤(T j).2.2 ∧ Odd (T j).2.2) ∧
      ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (r D : ℕ),
        0<r → 0<D → G.MultiplicityLE r → 0<Fintype.card V → G.maxDegree≤D →
        D≤r*(Fintype.card V-1) → (Fintype.card V:ℝ)≤(6-c)*((D:ℝ)/r) →
        (∑ v, ((D-G.degree v : ℕ):ℝ)) ≤ ε*Fintype.card V*D →
        ∃ j k, ∃ K : CoreSystem G D r (ξ (T j).1 (T j).2.1 (T j).2.2) (T j).1 (T j).2.1 (T j).2.2 k,
          let slots := (univ : Finset (Fin k × Bool)).filter (fun p => K.bip p.1=true ∨ p.2=true)
          0<slots.card ∧ slots.card≤5 ∧ ((Fintype.card V:ℝ)≤9*((D:ℝ)/r)/2 → slots.card≤4) :=
  WeightedPartition.partition_into_core_parts ξ cp c1 pos

/- The fixed-parameter decision works at every order, with one cut program
and one threshold shared by all graphs. The exponent is on the counted tests. -/
open Overfull.V69.Algorithm in
example (cuts : CitedCutAlgorithms) (edmonds : EdmondsMatchingPolytopeTheorem)
    (eight : PlantholtEight) (nine : PlantholtTipnisNine) (ten : PlantholtTipnisTen)
    (goldberg : GoldbergSeymourTheorem) :
    ∃ (P : CutPrograms) (T : ℕ), P.Valid ∧
      ∀ {n r : ℕ} {E : Type} [Fintype E] (G : Multigraph (Fin n) E)
        (μ : Sym2 (Fin n) → ℕ), (∀ p, μ p = (G.bundle p).card) →
        ∀ (hr : 0 < r), 0 < G.maxDegree → G.MultiplicityLE r →
        (parameterDecision T μ G.maxDegree r (P.odd μ) (P.rooted μ G.maxDegree) = true ↔
          G.Colorable G.maxDegree) ∧ parameterTests T μ G.maxDegree r (P.rooted μ G.maxDegree) ≤
          parameterCoefficient T (n-4*evenOrder G.maxDegree r hr)*(inputLength μ r)^8 := by
  obtain ⟨P,_,_,_,T,valid,all⟩ := uniform_density_algorithms cuts edmonds eight nine ten goldberg
    (c := 1/2) (by norm_num) (by norm_num)
  exact ⟨P,T,valid,fun G μ w hr pos cap => (all G μ w hr pos cap).2.2.1⟩

/- In the affirmative branch of Theorem 13.5, the output accounts for
every binary bundle and every one of the requested color slots. -/
open Overfull.V69 Overfull.V69.QuotientColor in
example (h : ℕ) {c : ℝ} (hc : 0 < c) : ∃ k : ℕ, ∀ {n : ℕ} {E : Type} [Fintype E]
    (G : Multigraph (Fin n) E) (μ : Sym2 (Fin n) → ℕ), (∀ p, μ p = (G.bundle p).card) →
    ∀ A : Finset (Fin n), A.card ≤ h → ∀ D r : ℕ, 0 < D → 0 < r → G.maxDegree ≤ D →
      ((Aᶜ.card : ℕ) : ℝ) ≤ (1-c)*D/r → (∀ u ∉ A, ∀ v ∉ A, u ≠ v → G.multiplicity u v ≤ r) →
      ((solve μ D r k A).isSome ↔ G.Colorable D) ∧ ∀ L, solve μ D r k A = some L →
        (∀ w ∈ L, 0 < w.2 ∧ G.SupportMatching w.1) ∧ (L.map Prod.snd).sum = D ∧
        ∀ p, (L.map (fun w => if p ∈ w.1 then w.2 else 0)).sum = μ p := by
  obtain ⟨k,correct⟩ := quotient_coloring h hc
  refine ⟨k,?_⟩
  intro n E _ G μ weights A small D r pos hr degree outer cap
  obtain ⟨decide,certificate⟩ := correct G μ weights A small D r pos hr degree outer cap
  exact ⟨decide,fun L found => (certificate L found).1⟩

/- The two negative answers returned by the regular solver exhibit
respectively a deficient odd cut and a genuine contracted Petersen graph. -/
open Overfull.V69.RegularAlgorithm in
example {n D : ℕ} {E : Type} [Fintype E] {G : Multigraph (Fin n) E} (answer : Answer n)
    (correct : Correct G D answer) :
    match answer with
    | .factorization => G.OneFactorization D
    | .oddCuts A => ¬G.OneFactorization D ∧ ∃ X ∈ A, Odd X.card ∧ (G.boundaryEdges X).card < D
    | .fiveSets C => ¬G.OneFactorization D ∧ ∃ c ∈ C, G.TightFamily D c.1 ∧
        ∃ π : Fin n → PetersenVertex, (∀ w, Multigraph.vertexFiber π w = c.2 w) ∧
          PetersenObstruction (G.contract π) D := by
  cases answer with
  | factorization => exact correct
  | oddCuts A =>
    obtain ⟨bad,⟨X,hX⟩,each⟩ := correct
    exact ⟨bad,X,hX,each X hX⟩
  | fiveSets C =>
    obtain ⟨bad,⟨c,hc⟩,each⟩ := correct
    obtain ⟨family,_,_,_,quotient⟩ := each c hc
    exact ⟨bad,c,hc,family,quotient⟩

open Finset SharpExpansion Overfull.V69.Sharp in
open scoped Classical in
example (D : ℕ) (large : 5 ≤ D) (odd : Odd D) :
    let q := evenOrder D 1 (by decide)
    ∃ (T : FiniteGraph) (B : Fin 6 → Finset T.Vertex),
      T.graph.order = 6*q-2 ∧ T.graph.Connected ∧ T.graph.Regular D ∧ T.graph.maxDegree = D ∧
      T.graph.Feasible D ∧ T.graph.MultiplicityLE 1 ∧ T.graph.chromaticIndex = D+1 ∧
      (∀ i, (B i).card = q-1 ∧ T.graph.Tight D (B i) ∧
        ∀ x ∈ B i, ∀ y ∈ B i, x ≠ y → T.graph.multiplicity x y = 1) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ X : Finset T.Vertex, T.graph.Tight D X ↔
        X.card = 1 ∨ Xᶜ.card = 1 ∨ ∃ i, X = B i ∨ Xᶜ = B i) ∧
      ∀ X : Fin 5 → Finset T.Vertex, T.graph.TightFamily D X →
        (univ \ univ.biUnion X).card = q+3 :=
  six_cliques D large odd

open Finset SharpExpansion Overfull.V69.Sharp in
open scoped Classical in
example (eight : PlantholtEight) (nine : PlantholtTipnisNine) (D : ℕ) (large : 5 ≤ D) (odd : Odd D) :
    let q := evenOrder D 1 (by decide)
    ∃ S : PuncturedFamily D q, ∀ i : Fin 5, ∃ (W : Type) (_ : Fintype W) (π : S.T.Vertex → W),
      Function.Surjective π ∧ (∀ u v, π u = π v ↔ u = v ∨
        ∃ j, j ≠ i ∧ u ∈ S.blocks j ∧ v ∈ S.blocks j) ∧
      (S.T.graph.contract π).order = q+7 ∧ ¬ (S.T.graph.contract π).Colorable D ∧
      ∀ X : Finset W, X ≠ univ → ((S.T.graph.contract π).inducedOn X).Colorable D :=
  five_cliques eight nine D large odd

example (edmonds : EdmondsMatchingPolytopeTheorem) (ten : PlantholtTipnisTen) :
    RegularCharacterization := regular_via_part_one edmonds ten

example (e : EdmondsMatchingPolytopeTheorem) (h₈ : PlantholtEight)
    (h₉ : PlantholtTipnisNine) (h₁₀ : PlantholtTipnisTen) : StructureTheorem :=
  structure_of_edmonds e h₈ h₉ h₁₀

example (e : EdmondsMatchingPolytopeTheorem) (h₈ : PlantholtEight)
    (h₉ : PlantholtTipnisNine) (h₁₀ : PlantholtTipnisTen) : GeneralCharacterization :=
  general_of_structure (structure_of_edmonds e h₈ h₉ h₁₀)

open scoped Classical in
example {V E : Type} [Fintype V] [Fintype E] (G : Multigraph V E) (D r : ℕ)
    (pos : 0 < D) (v₀ : V) (order : 8 ≤ Fintype.card V)
    (hyp : (G.Regular D ∧ G.MultiplicityLE r ∧ r * Fintype.card V < 6*D) ∨
      ∃ z, (∀ v, v ≠ z → G.degree v = D) ∧
      (∀ u v, u ≠ z → v ≠ z → G.multiplicity u v ≤ r) ∧ r*(Fintype.card V-1) < 5*D) :
    (Finset.univ.filter (fun X : Finset V => v₀ ∈ X ∧ (G.boundaryEdges X).card ≤ D)).card
      ≤ 32*(Fintype.card V-5)*(Fintype.card V-6) :=
  Overfull.V69.LowCut.low_cut_count G hyp pos v₀ order

example {a : ℕ} {E : Type} [Fintype E] (G : Multigraph (Fin a) E)
    (μ : Sym2 (Fin a) → ℕ) (hμ : ∀ p, μ p = (G.bundle p).card) (D : ℕ) :
    (Overfull.V69.BoundedOrder.color μ D).isSome ↔ ∃ color : E → Fin D, G.Proper color :=
  Overfull.V69.BoundedOrder.color_isSome_iff μ G hμ D

example {V E : Type} [Fintype V] [Fintype E] (G : Multigraph V E) (D : ℕ)
    (S : Finset V) (cover : ∀ e, (G.ends e).1 ∈ S ∨ (G.ends e).2 ∈ S)
    (degree : ∀ v, G.degree v ≤ D) (bad : ¬G.Colorable D) :
    ∃ U : Finset V, U.card ≤ 3*S.card-1 ∧ ¬(G.inducedOn U).Colorable D :=
  Overfull.V69.Cover.bounded_cover_witness G S cover degree bad

/-! Theorem 4.1. -/

open scoped Classical in
example
    (edmonds : ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (x : E → ℝ),
      (∀ e, 0 ≤ x e) → (∀ v, ∑ e ∈ G.incidentEdges v, x e = 1) →
      (∀ S : Finset V, Odd S.card → 1 ≤ ∑ e ∈ G.boundaryEdges S, x e) →
      ∃ (ι : Type) (_ : Fintype ι) (M : ι → Finset E) (p : ι → ℝ),
        (∀ i, G.IsPerfectMatching (M i)) ∧ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
        ∀ e, ∑ i, (if e ∈ M i then p i else 0) = x e) :
    ∃ a : ℝ, 0 < a ∧ ∃ D₀ : ℕ, 0 < D₀ ∧
      ∀ (D r : ℕ) (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (k : ℕ)
        (part : V → Option (Fin k)),
        0 < r → D₀ * r ≤ D → G.Regular D → Even (Fintype.card V) → G.MultiplicityLE r →
        (∀ S : Finset V, Odd S.card → D ≤ (G.boundaryEdges S).card) →
        1 ≤ k → k ≤ 5 → (∀ i, 3 ≤ (Finset.univ.filter fun v => part v = some i).card) →
        (r : ℝ) * (Finset.univ.filter fun v => part v = none).card ≤ a * D →
        (∀ v, part v ≠ none → ((G.boundaryGraph part).degree v : ℝ) ≤ a * D) →
        (r : ℝ) * (G.boundaryCopies part).card ≤ a * (D : ℝ)^2 →
        G.BoundaryColoring D part ∨ G.FiveShoreStructure D part :=
  boundary_alternative edmonds

/-! Theorem 6.1. -/

open scoped Classical in
example
    (edmonds : ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (x : E → ℝ),
      (∀ e, 0 ≤ x e) → (∀ v, ∑ e ∈ G.incidentEdges v, x e = 1) →
      (∀ S : Finset V, Odd S.card → 1 ≤ ∑ e ∈ G.boundaryEdges S, x e) →
      ∃ (ι : Type) (_ : Fintype ι) (M : ι → Finset E) (p : ι → ℝ),
        (∀ i, G.IsPerfectMatching (M i)) ∧ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
        ∀ e, ∑ i, (if e ∈ M i then p i else 0) = x e) :
    ∀ c : ℝ, 0 < c → c < 1 → ∃ N₀ : ℕ, 0 < N₀ ∧
      ∀ (D r : ℕ) (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E),
        0 < r → 0 < D → N₀ ≤ Fintype.card V → Even (Fintype.card V) →
        (∀ v, G.degree v = D) →
        ((∀ v, G.degree v ≤ D) ∧
          ∀ X : Finset V, Odd X.card → 2 * G.inducedEdgeCount X ≤ D * (X.card - 1)) →
        (∀ u v, G.multiplicity u v ≤ r) →
        (r : ℝ) * Fintype.card V ≤ (6 - c) * D →
        (¬ ∃ color : E → Fin D, G.Proper color ∧ ∀ v i, ∃ e, G.Incident v e ∧ color e = i) →
        ∃ X : Fin 5 → Finset V,
          ((∀ i, 3 ≤ (X i).card ∧ (Odd (X i).card ∧
              2 * G.inducedEdgeCount (X i) = D * ((X i).card - 1))) ∧
            ∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
          ((Finset.univ : Finset V) \ Finset.univ.biUnion X).card = 5 :=
  fiveTight_of_edmonds edmonds

/-! Theorem 1.2. -/

open scoped Classical in
example
    (edmonds : ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (x : E → ℝ),
      (∀ e, 0 ≤ x e) → (∀ v, ∑ e ∈ G.incidentEdges v, x e = 1) →
      (∀ S : Finset V, Odd S.card → 1 ≤ ∑ e ∈ G.boundaryEdges S, x e) →
      ∃ (ι : Type) (_ : Fintype ι) (M : ι → Finset E) (p : ι → ℝ),
        (∀ i, G.IsPerfectMatching (M i)) ∧ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
        ∀ e, ∑ i, (if e ∈ M i then p i else 0) = x e) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ (r n m D : ℕ), 0 < r → n₀ ≤ n →
      ∀ G : Multigraph (Fin n) (Fin m), G.MultiplicityLE r → (∀ v, G.degree v = D) →
        D > r * (2 * (n / 10) - 1) →
        ((∃ color : Fin m → Fin D, G.Proper color ∧
          ∀ v i, ∃ e, G.Incident v e ∧ color e = i) ↔
          ∀ X : Finset (Fin n), Odd X.card →
            2 * G.inducedEdgeCount X ≤ D * (X.card - 1)) :=
  regular_of_edmonds edmonds

/-! Theorem 1.1. -/

open scoped Classical in
example
    (edmonds : ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (x : E → ℝ),
      (∀ e, 0 ≤ x e) → (∀ v, ∑ e ∈ G.incidentEdges v, x e = 1) →
      (∀ S : Finset V, Odd S.card → 1 ≤ ∑ e ∈ G.boundaryEdges S, x e) →
      ∃ (ι : Type) (_ : Fintype ι) (M : ι → Finset E) (p : ι → ℝ),
        (∀ i, G.IsPerfectMatching (M i)) ∧ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
        ∀ e, ∑ i, (if e ∈ M i then p i else 0) = x e)
    (ten : PlantholtTipnisTen) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ (r n m : ℕ), 0 < r → n₀ ≤ n →
      ∀ G : Multigraph (Fin n) (Fin m), G.MultiplicityLE r →
        G.maxDegree > r * (2 * ((n - 1) / 8) - 1) →
        (G.chromaticIndex = G.maxDegree ↔
          ∀ X : Finset (Fin n), Odd X.card →
            2 * G.inducedEdgeCount X ≤ G.maxDegree * (X.card - 1)) :=
  general_of_edmonds edmonds ten

open scoped Classical in
example (boundary : BoundaryAlternativeTheorem) :
    ∀ c : ℝ, 0 < c → c < 1 → ∃ N₀ : ℕ, 0 < N₀ ∧
      ∀ (D r : ℕ) (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E),
        0 < r → 0 < D → N₀ ≤ Fintype.card V → Even (Fintype.card V) →
        (∀ v, G.degree v = D) →
        ((∀ v, G.degree v ≤ D) ∧
          ∀ X : Finset V, Odd X.card → 2 * G.inducedEdgeCount X ≤ D * (X.card - 1)) →
        (∀ u v, G.multiplicity u v ≤ r) →
        (r : ℝ) * Fintype.card V ≤ (6 - c) * D →
        (¬ ∃ color : E → Fin D, G.Proper color ∧ ∀ v i, ∃ e, G.Incident v e ∧ color e = i) →
        ∃ X : Fin 5 → Finset V,
          ((∀ i, 3 ≤ (X i).card ∧ (Odd (X i).card ∧
              2 * G.inducedEdgeCount (X i) = D * ((X i).card - 1))) ∧
            ∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
          ((Finset.univ : Finset V) \ Finset.univ.biUnion X).card = 5 :=
  fiveTight_of_boundary boundary

example (boundary : BoundaryAlternativeTheorem) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ (r n m D : ℕ), 0 < r → n₀ ≤ n →
      ∀ G : Multigraph (Fin n) (Fin m), G.MultiplicityLE r → (∀ v, G.degree v = D) →
        D > r * (2 * (n / 10) - 1) →
        ((∃ color : Fin m → Fin D, G.Proper color ∧
          ∀ v i, ∃ e, G.Incident v e ∧ color e = i) ↔
          ∀ X : Finset (Fin n), Odd X.card →
            2 * G.inducedEdgeCount X ≤ D * (X.card - 1)) :=
  regular_of_boundary boundary

example (boundary : BoundaryAlternativeTheorem) (ten : PlantholtTipnisTen) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ (r n m : ℕ), 0 < r → n₀ ≤ n →
      ∀ G : Multigraph (Fin n) (Fin m), G.MultiplicityLE r →
        G.maxDegree > r * (2 * ((n - 1) / 8) - 1) →
        (G.chromaticIndex = G.maxDegree ↔
          ∀ X : Finset (Fin n), Odd X.card →
            2 * G.inducedEdgeCount X ≤ G.maxDegree * (X.card - 1)) :=
  general_of_boundary boundary ten

example (structureThm : StructureTheorem) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ (r n m : ℕ), 0 < r → n₀ ≤ n →
      ∀ G : Multigraph (Fin n) (Fin m), G.MultiplicityLE r →
        G.maxDegree > r * (2 * ((n - 1) / 8) - 1) →
        (G.chromaticIndex = G.maxDegree ↔
          ∀ X : Finset (Fin n), Odd X.card →
            2 * G.inducedEdgeCount X ≤ G.maxDegree * (X.card - 1)) :=
  general_of_structure structureThm

example (structureThm : StructureTheorem) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ (r n m D : ℕ), 0 < r → n₀ ≤ n →
      ∀ G : Multigraph (Fin n) (Fin m), G.MultiplicityLE r → (∀ v, G.degree v = D) →
        D > r * (2 * (n / 10) - 1) →
        ((∃ color : Fin m → Fin D, G.Proper color ∧
          ∀ v i, ∃ e, G.Incident v e ∧ color e = i) ↔
          ∀ X : Finset (Fin n), Odd X.card →
            2 * G.inducedEdgeCount X ≤ D * (X.card - 1)) :=
  regular_of_structure structureThm

example : ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ r : ℕ, 0 < r →
    (∀ n : ℕ, n₀ ≤ n → let Δ := r * (2 * ((n - 1) / 8) - 1)
      ∃ T : SharpExpansion.FiniteGraph, Fintype.card T.Vertex = n ∧ T.graph.Connected ∧
        T.graph.maxDegree = Δ ∧ (∀ u v, T.graph.multiplicity u v ≤ r) ∧
        (∀ X : Finset T.Vertex, Odd X.card → 2 * T.graph.inducedEdgeCount X ≤ Δ * (X.card - 1)) ∧
        T.graph.chromaticIndex = Δ + 1) ∧
    (∀ n : ℕ, n₀ ≤ n → Even n → let Δ := r * (2 * (n / 10) - 1)
      ∃ T : SharpExpansion.FiniteGraph, Fintype.card T.Vertex = n ∧ T.graph.Connected ∧
        (∀ v, T.graph.degree v = Δ) ∧ (∀ u v, T.graph.multiplicity u v ≤ r) ∧
        (∀ X : Finset T.Vertex, Odd X.card → 2 * T.graph.inducedEdgeCount X ≤ Δ * (X.card - 1)) ∧
        T.graph.chromaticIndex = Δ + 1) := SharpExpansion.main_sharpness

example (Δ r : ℕ) (hr : 0 < r) (hΔ : 0 < Δ) (large : 4*r ≤ Δ) :
    let q := evenOrder Δ r hr
    ∃ (m : ℕ) (G : Multigraph (Fin (4*q+2)) (Fin m)),
      G.Feasible Δ ∧ (∀ u v, G.multiplicity u v ≤ r) ∧ Δ < G.chromaticIndex ∧
      ∀ X : Fin 4 → Finset (Fin (4*q+2)), G.TightFamily Δ X →
      ∀ S, G.DescribedObstruction Δ X S → ∀ u ∉ S.1, G.degree u = 4*r-1 :=
  endpointSharpness_four Δ r hr hΔ large
