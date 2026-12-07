import Overfull.V64InteriorColoring

/-! Theorem 1.4(1), the regular case of the structure theorem, from
Theorem 6.1, Lemma 8.2(1) and the theorem of Plantholt and Tipnis on
multigraphs with ten vertices. -/

namespace Overfull.V64

open Finset
open scoped Classical

/-- The theorem of Plantholt and Tipnis cited in the proof of Theorem 1.4
[PT10, Theorem 1]: a feasible `Δ`-regular multigraph on ten vertices without
a 1-factorization belongs to `ℛ_Δ`, for a suitable naming of its vertices
and edge copies. -/
def PlantholtTipnisTen : Prop :=
  ∀ (D : ℕ) (W F : Type) [Fintype W] [Fintype F] (Q : Multigraph W F),
    Fintype.card W = 10 → Q.Feasible D → Q.Regular D → ¬ Q.OneFactorization D →
    ∃ (σ : W ≃ PetersenVertex) (b : ℕ) (j : F ≃ Fin b), PetersenObstruction (Q.reindex σ j) D

namespace Multigraph

variable {V W E : Type*} [Fintype E] (G : Multigraph V E)

/-- The copies between two distinct vertices of a contraction. -/
theorem multiplicity_contract (π : V → W) {a b : W} (ne : a ≠ b) :
    (G.contract π).multiplicity a b =
      (univ.filter fun e : E => (π (G.ends e).1,π (G.ends e).2) = (a,b) ∨
        (π (G.ends e).1,π (G.ends e).2) = (b,a)).card := by
  change ((G.contract π).parallelEdges a b).card = _
  apply card_bij (fun (e : G.SurvivingEdge π) _ => e.val)
  · intro e he
    have joins : (G.contract π).Joins a b e := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _,joins⟩
  · intro e _ f _ h
    exact Subtype.ext h
  · intro e he
    have pair := (mem_filter.mp he).2
    have survives : π (G.ends e).1 ≠ π (G.ends e).2 := by
      rcases pair with h | h
      · have h1 : π (G.ends e).1 = a := congrArg Prod.fst h
        have h2 : π (G.ends e).2 = b := congrArg Prod.snd h
        rw [h1,h2]
        exact ne
      · have h1 : π (G.ends e).1 = b := congrArg Prod.fst h
        have h2 : π (G.ends e).2 = a := congrArg Prod.snd h
        rw [h1,h2]
        exact ne.symm
    exact ⟨⟨e,survives⟩,mem_filter.mpr ⟨mem_univ _,pair⟩,rfl⟩

end Multigraph

/-- The quotient map that contracts five disjoint sets omitting exactly five
vertices: ten classes, namely the five sets and five single vertices. -/
theorem exists_five_set_quotient {V : Type} [Fintype V] (X : Fin 5 → Finset V)
    (disjoint : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (five : ((univ : Finset V) \ univ.biUnion X).card = 5) :
    ∃ (W : Type) (_ : Fintype W) (π : V → W) (lab : Fin 5 → W),
      Fintype.card W = 10 ∧ Function.Injective lab ∧
      (∀ i, Multigraph.vertexFiber π (lab i) = X i) ∧
      ∀ w, w ∉ Set.range lab → ∃ v, Multigraph.vertexFiber π w = {v} := by
  obtain ⟨S,hS⟩ : ∃ S : Finset V, S = univ \ univ.biUnion X := ⟨_,rfl⟩
  rw [← hS] at five
  have outside {v : V} {i : Fin 5} (hv : v ∈ X i) : v ∉ S := by
    rw [hS]
    exact fun h => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨i,mem_univ _,hv⟩)
  have index (v : V) (hv : v ∉ S) : ∃ i, v ∈ X i := by
    by_contra none
    apply hv
    rw [hS]
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => by
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      exact none ⟨i,hi⟩⟩
  obtain ⟨π,piIn,piOut⟩ : ∃ π : V → Fin 5 ⊕ S,
      (∀ v (h : v ∈ S), π v = .inr ⟨v,h⟩) ∧
      (∀ v (h : v ∉ S), π v = .inl (index v h).choose) :=
    ⟨fun v => if h : v ∈ S then .inr ⟨v,h⟩ else .inl (index v h).choose,
      fun v h => by simp only [dite_eq_left h],fun v h => by simp only [dite_eq_right h]⟩
  have piSet {v : V} {i : Fin 5} (hv : v ∈ X i) : π v = .inl i := by
    have out := outside hv
    have chosen := (index v out).choose_spec
    have same : (index v out).choose = i := by
      by_contra ne
      exact disjoint_left.mp (disjoint _ _ ne) chosen hv
    rw [piOut v out,same]
  refine ⟨Fin 5 ⊕ S,inferInstance,π,Sum.inl,?_,Sum.inl_injective,?_,?_⟩
  · rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,five]
  · intro i
    ext v
    rw [Multigraph.mem_vertexFiber]
    constructor
    · intro h
      by_cases hv : v ∈ S
      · rw [piIn v hv] at h
        exact (Sum.inr_ne_inl h).elim
      · have chosen := (index v hv).choose_spec
        rw [piOut v hv] at h
        rw [← Sum.inl.inj h]
        exact chosen
    · exact piSet
  · intro w hw
    cases w with
    | inl i => exact (hw (Set.mem_range_self i)).elim
    | inr s =>
      refine ⟨s.val,?_⟩
      ext v
      rw [Multigraph.mem_vertexFiber,mem_singleton]
      constructor
      · intro h
        by_cases hv : v ∈ S
        · rw [piIn v hv] at h
          exact congrArg Subtype.val (Sum.inr.inj h)
        · rw [piOut v hv] at h
          exact (Sum.inl_ne_inr h).elim
      · rintro rfl
        exact piIn s.val s.property

/-- Theorem 1.4(1). A feasible `Δ`-regular multigraph of large order `n`
with `rn ≤ (6-c)Δ` and no edge `Δ`-coloring has five disjoint nontrivial
tight odd sets omitting exactly five vertices, whose contraction belongs to
`ℛ_Δ`; at `n = 5q` each set has `q-1` vertices. -/
theorem regular_structure (fiveTight : FiveTightTheorem)
    (ten : PlantholtTipnisTen) :
    ∀ c : ℝ, 0 < c → c < 1 → ∃ n₀ : ℕ, 0 < n₀ ∧
      ∀ (D r : ℕ) (hr : 0 < r) (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E),
        n₀ ≤ Fintype.card V → 0 < D → G.Feasible D → G.MultiplicityLE r → ¬ G.Colorable D →
        G.Regular D → (r:ℝ) * Fintype.card V ≤ (6-c)*D →
        G.RegularStructure D (evenOrder D r hr) := by
  intro c cp c1
  obtain ⟨N₀,N₀pos,five⟩ := fiveTight c cp c1
  obtain ⟨q₀,_,glue⟩ := contraction_of_tight_sets fiveTight
  refine ⟨max N₀ (6*q₀),lt_of_lt_of_le N₀pos (le_max_left _ _),?_⟩
  intro D r hr V E _ _ G large hD feasible cap noColor reg dense
  have nN : N₀ ≤ Fintype.card V := (le_max_left _ _).trans large
  have nq : 6*q₀ ≤ Fintype.card V := (le_max_right _ _).trans large
  have bad : ¬ G.OneFactorization D := fun h =>
    noColor ((G.colorable_iff_oneFactorization_of_regular reg).mpr h)
  have even : Even (Fintype.card V) := G.even_order_of_regular_noOverfull hD reg feasible.2
  obtain ⟨X,family,missing⟩ := five D r V E G hr hD nN even reg feasible cap dense bad
  have capacity := evenOrder_capacity D hr
  have q2 := evenOrder_two_le D hr
  have lower (i : Fin 5) : evenOrder D r hr - 1 ≤ (X i).card :=
    Multigraph.size_of_tight_family hr cap family i
  have rn : r * Fintype.card V ≤ 6 * D := by
    have real : (r:ℝ) * Fintype.card V ≤ 6 * D := by
      have cD : 0 ≤ c * (D:ℝ) := mul_nonneg cp.le (Nat.cast_nonneg D)
      linarith
    exact_mod_cast real
  have nle : Fintype.card V ≤ 6 * (evenOrder D r hr - 1) := by
    have h : r * Fintype.card V ≤ r * (6 * (evenOrder D r hr - 1)) :=
      calc r * Fintype.card V ≤ 6 * D := rn
        _ ≤ 6 * (r * (evenOrder D r hr - 1)) := Nat.mul_le_mul_left 6 capacity
        _ = r * (6 * (evenOrder D r hr - 1)) := Nat.mul_left_comm 6 r _
    exact Nat.le_of_mul_le_mul_left h hr
  have qlarge : q₀ ≤ evenOrder D r hr := by omega
  have total : (∑ i, (X i).card) + 5 = Fintype.card V := by
    have union : (univ.biUnion X).card = ∑ i, (X i).card :=
      card_biUnion fun i _ j _ ne => family.2 i j ne
    have split := card_sdiff_add_card_eq_card (subset_univ (univ.biUnion X))
    rw [missing,card_univ,union] at split
    omega
  have upper (i : Fin 5) : (X i).card ≤ 4 * evenOrder D r hr - 1 := by
    have rest := card_nsmul_le_sum (univ.erase i) (fun j => (X j).card) (evenOrder D r hr - 1)
      (fun j _ => lower j)
    have four : (univ.erase i).card = 4 := by
      rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    rw [four,smul_eq_mul] at rest
    have split := add_sum_erase univ (fun j => (X j).card) (mem_univ i)
    omega
  obtain ⟨W,instW,π,lab,tenVertices,labInj,fiberSet,fiberPoint⟩ :=
    exists_five_set_quotient X family.2 missing
  have tight (w : W) : G.Tight D (Multigraph.vertexFiber π w) := by
    by_cases hw : w ∈ Set.range lab
    · obtain ⟨i,rfl⟩ := hw
      rw [fiberSet i]
      exact (family.1 i).2
    · obtain ⟨v,hv⟩ := fiberPoint w hw
      rw [hv]
      exact G.tight_singleton D v
  obtain ⟨⟨Qfeasible,_,_⟩,later⟩ := glue D r hr hD V W E G π feasible cap tight
  obtain ⟨_,extend,_⟩ := later qlarge (fun w => by
    by_cases hw : w ∈ Set.range lab
    · obtain ⟨i,rfl⟩ := hw
      rw [fiberSet i]
      exact upper i
    · obtain ⟨v,hv⟩ := fiberPoint w hw
      rw [hv,card_singleton]
      omega)
  have Qreg := G.regular_contract π feasible reg tight
  have noFactor : ¬ (G.contract π).OneFactorization D := by
    intro h
    obtain ⟨col,proper⟩ :=
      ((G.contract π).colorable_iff_oneFactorization_of_regular Qreg).mpr h
    obtain ⟨C,hC,_⟩ := extend col proper
    exact noColor ⟨C,hC⟩
  obtain ⟨σ,b,j,petersen⟩ := ten D W (G.SurvivingEdge π) (G.contract π) tenVertices
    Qfeasible Qreg noFactor
  refine ⟨X,family,missing,fun endpoint i =>
    Multigraph.regular_endpoint_sizes hr cap family missing endpoint i,b,
    (G.contract π).reindex σ j,petersen,?_⟩
  refine ⟨fun v => σ (π v.val),⟨fun i => σ (lab i),fun i k h => labInj (σ.injective h)⟩,
    fun i => ⟨Option.some_ne_none _,?_⟩,?_,?_⟩
  · ext v
    rw [mem_filter]
    constructor
    · intro hv
      have place : π v = lab i := by
        rw [← Multigraph.mem_vertexFiber,fiberSet i]
        exact hv
      exact ⟨mem_univ _,mem_univ _,congrArg σ place⟩
    · rintro ⟨_,_,h⟩
      rw [← fiberSet i,Multigraph.mem_vertexFiber]
      exact σ.injective h
  · intro u hu
    rw [ite_eq_right (Option.some_ne_none u)]
    have eq : u = σ (σ.symm u) := (σ.apply_symm_apply u).symm
    have away : σ.symm u ∉ Set.range lab := by
      rintro ⟨i,hi⟩
      exact hu (Set.mem_range.mpr ⟨i,(congrArg σ hi).trans eq.symm⟩)
    obtain ⟨v₀,hv₀⟩ := fiberPoint _ away
    apply card_eq_one.mpr
    refine ⟨⟨v₀,mem_univ _⟩,?_⟩
    ext v
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨_,h⟩
      have place : π v.val = σ.symm u := σ.injective (h.trans eq)
      have mem : v.val ∈ Multigraph.vertexFiber π (σ.symm u) :=
        Multigraph.mem_vertexFiber.mpr place
      rw [hv₀,mem_singleton] at mem
      exact Subtype.ext mem
    · rintro rfl
      refine ⟨mem_univ _,?_⟩
      have mem : v₀ ∈ Multigraph.vertexFiber π (σ.symm u) := by
        rw [hv₀]
        exact mem_singleton_self v₀
      rw [eq]
      exact congrArg σ (Multigraph.mem_vertexFiber.mp mem)
  · intro u v ne _ _
    obtain ⟨a₁,rfl⟩ := σ.surjective u
    obtain ⟨a₂,rfl⟩ := σ.surjective v
    have ne' : a₁ ≠ a₂ := fun h => ne (congrArg σ h)
    rw [Multigraph.reindex_multiplicity,G.multiplicity_contract π ne']
    congr 1
    ext e
    rw [mem_filter,mem_filter]
    constructor
    · rintro ⟨_,_,_,h⟩
      refine ⟨mem_univ _,?_⟩
      rcases h with h | h
      · exact Or.inl (Prod.ext (σ.injective (congrArg Prod.fst h))
          (σ.injective (congrArg Prod.snd h)))
      · exact Or.inr (Prod.ext (σ.injective (congrArg Prod.fst h))
          (σ.injective (congrArg Prod.snd h)))
    · rintro ⟨_,h⟩
      refine ⟨G.mem_inducedEdges.mpr ⟨mem_univ _,mem_univ _⟩,mem_univ _,mem_univ _,?_⟩
      rcases h with h | h
      · exact Or.inl (Prod.ext (congrArg σ (congrArg Prod.fst h))
          (congrArg σ (congrArg Prod.snd h)))
      · exact Or.inr (Prod.ext (congrArg σ (congrArg Prod.fst h))
          (congrArg σ (congrArg Prod.snd h)))

/-- Theorem 1.4(1) for multigraphs on initial segments, in the form of the
first clause of `StructureTheorem`. -/
theorem regular_structure_fin (fiveTight : FiveTightTheorem)
    (ten : PlantholtTipnisTen) :
    ∀ c : ℝ, 0 < c → c < 1 → ∃ n₀ : ℕ, 0 < n₀ ∧
      ∀ (n m D r : ℕ) (hr : 0 < r) (G : Multigraph (Fin n) (Fin m)),
        n₀ ≤ n → 0 < D → G.Feasible D → G.MultiplicityLE r → D < G.chromaticIndex →
        G.Regular D → (r:ℝ)*n ≤ (6-c)*D → G.RegularStructure D (evenOrder D r hr) := by
  intro c cp c1
  obtain ⟨n₀,pos,general⟩ := regular_structure fiveTight ten c cp c1
  refine ⟨n₀,pos,?_⟩
  intro n m D r hr G large hD feasible cap chromatic reg dense
  exact general D r hr (Fin n) (Fin m) G (by rw [Fintype.card_fin]; exact large) hD feasible cap
    (fun col => absurd (G.chromaticIndex_le_of_colorable col) (by omega)) reg
    (by rw [Fintype.card_fin]; exact dense)

end Overfull.V64
