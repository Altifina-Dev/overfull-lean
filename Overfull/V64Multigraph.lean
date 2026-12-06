import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Find

/-! Finite loopless multigraphs with distinct edge labels. The order of the
two ends is used only for counting. An edge coloring is a function on labels,
including an independent input for each parallel copy. -/

namespace Overfull.V64

structure Multigraph (V E : Type*) where
  ends : E → V × V
  loopless : ∀ e, (ends e).1 ≠ (ends e).2

namespace Multigraph

open Finset

variable {V E : Type*} (G : Multigraph V E)

def order [Fintype V] (_G : Multigraph V E) : ℕ := Fintype.card V

def Incident (v : V) (e : E) : Prop :=
  v = (G.ends e).1 ∨ v = (G.ends e).2

noncomputable def incidentEdges [Fintype E] (v : V) : Finset E := by
  classical exact univ.filter (G.Incident v)

@[simp] theorem mem_incidentEdges [Fintype E] {v : V} {e : E} :
    e ∈ G.incidentEdges v ↔ G.Incident v e := by
  classical simp [incidentEdges]

noncomputable def degree [Fintype E] (v : V) : ℕ := (G.incidentEdges v).card

noncomputable def maxDegree [Fintype V] [Fintype E] : ℕ := univ.sup G.degree

theorem degree_le_maxDegree [Fintype V] [Fintype E] (v : V) :
    G.degree v ≤ G.maxDegree := Finset.le_sup (f := G.degree) (mem_univ v)

def Regular [Fintype E] (d : ℕ) : Prop := ∀ v, G.degree v = d

def Joins (u v : V) (e : E) : Prop :=
  G.ends e = (u, v) ∨ G.ends e = (v, u)

noncomputable def parallelEdges [Fintype E] (u v : V) : Finset E := by
  classical exact univ.filter (G.Joins u v)

noncomputable def multiplicity [Fintype E] (u v : V) : ℕ :=
  (G.parallelEdges u v).card

def MultiplicityLE [Fintype E] (r : ℕ) : Prop := ∀ u v, G.multiplicity u v ≤ r

noncomputable def inducedEdges [Fintype E] (X : Finset V) : Finset E := by
  classical exact univ.filter fun e => (G.ends e).1 ∈ X ∧ (G.ends e).2 ∈ X

@[simp] theorem mem_inducedEdges [Fintype E] {X : Finset V} {e : E} :
    e ∈ G.inducedEdges X ↔ (G.ends e).1 ∈ X ∧ (G.ends e).2 ∈ X := by
  classical simp [inducedEdges]

noncomputable def inducedEdgeCount [Fintype E] (X : Finset V) : ℕ :=
  (G.inducedEdges X).card

def NoOverfull [Fintype E] (d : ℕ) : Prop :=
  ∀ X : Finset V, Odd X.card → 2 * G.inducedEdgeCount X ≤ d * (X.card - 1)

def Feasible [Fintype E] (d : ℕ) : Prop :=
  (∀ v, G.degree v ≤ d) ∧ G.NoOverfull d

def Proper {C : Type*} (color : E → C) : Prop :=
  ∀ ⦃v e f⦄, G.Incident v e → G.Incident v f → color e = color f → e = f

def Colorable (d : ℕ) : Prop := ∃ color : E → Fin d, G.Proper color

/-- Every color class is a perfect matching of edge copies. -/
def OneFactorization (d : ℕ) : Prop :=
  ∃ color : E → Fin d, G.Proper color ∧
    ∀ v i, ∃ e, G.Incident v e ∧ color e = i

theorem exists_colorable [Fintype E] : ∃ d, G.Colorable d := by
  refine ⟨Fintype.card E, Fintype.equivFin E, ?_⟩
  intro v e f he hf same
  exact (Fintype.equivFin E).injective same

noncomputable def chromaticIndex [Fintype E] : ℕ := by
  classical exact Nat.find G.exists_colorable

theorem colorable_chromaticIndex [Fintype E] : G.Colorable G.chromaticIndex := by
  classical exact Nat.find_spec G.exists_colorable

theorem Colorable.mono {d k : ℕ} (h : G.Colorable d) (hk : d ≤ k) : G.Colorable k := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun e => (c e).castLE hk, ?_⟩
  intro v e f he hf same
  exact hc he hf (Fin.ext (congrArg (fun t : Fin k => t.val) same))

theorem chromaticIndex_le_of_colorable [Fintype E] {k : ℕ} (h : G.Colorable k) :
    G.chromaticIndex ≤ k := by
  classical exact Nat.find_min' G.exists_colorable h

theorem colorable_of_chromaticIndex_le [Fintype E] {k : ℕ} (h : G.chromaticIndex ≤ k) :
    G.Colorable k := Colorable.mono G G.colorable_chromaticIndex h

private theorem incidentColor_injective [Fintype E] {C : Type*} {c : E → C}
    (hc : G.Proper c) (v : V) :
    Function.Injective (fun e : G.incidentEdges v => c e.val) := by
  intro e f same
  exact Subtype.ext (hc (G.mem_incidentEdges.mp e.property)
    (G.mem_incidentEdges.mp f.property) same)

theorem degree_le_of_colorable [Fintype E] {k : ℕ} (h : G.Colorable k) (v : V) :
    G.degree v ≤ k := by
  classical
  obtain ⟨c, hc⟩ := h
  simpa only [degree, Fintype.card_coe, Fintype.card_fin] using
    Fintype.card_le_of_injective _ (G.incidentColor_injective hc v)

theorem maxDegree_le_chromaticIndex [Fintype V] [Fintype E] :
    G.maxDegree ≤ G.chromaticIndex :=
  Finset.sup_le fun v _ => G.degree_le_of_colorable G.colorable_chromaticIndex v

theorem chromaticIndex_eq_maxDegree_iff [Fintype V] [Fintype E] :
    G.chromaticIndex = G.maxDegree ↔ G.Colorable G.maxDegree :=
  ⟨fun h => G.colorable_of_chromaticIndex_le h.le,
    fun h => le_antisymm (G.chromaticIndex_le_of_colorable h) G.maxDegree_le_chromaticIndex⟩

theorem colorable_iff_oneFactorization_of_regular [Fintype E] {d : ℕ} (hreg : G.Regular d) :
    G.Colorable d ↔ G.OneFactorization d := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, hc, fun v i => ?_⟩
    let f : G.incidentEdges v → Fin d := fun e => c e.val
    have bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨G.incidentColor_injective hc v, by
          simpa only [degree, Fintype.card_coe, Fintype.card_fin] using hreg v⟩
    obtain ⟨e, he⟩ := bij.surjective i
    exact ⟨e.val, G.mem_incidentEdges.mp e.property, he⟩
  · rintro ⟨c, hc, _⟩
    exact ⟨c, hc⟩

noncomputable def colorClassEdges [Fintype E] {C : Type*} (c : E → C) (X : Finset V)
    (i : C) : Finset E := by
  classical
  exact (G.inducedEdges X).filter fun e => c e = i

@[simp] theorem mem_colorClassEdges [Fintype E] {C : Type*} {c : E → C}
    {X : Finset V} {i : C} {e : E} :
    e ∈ G.colorClassEdges c X i ↔ e ∈ G.inducedEdges X ∧ c e = i := by
  classical simp only [colorClassEdges, mem_filter]

noncomputable def endVertices (e : E) : Finset V := by
  classical exact {(G.ends e).1, (G.ends e).2}

@[simp] theorem mem_endVertices {e : E} {v : V} :
    v ∈ G.endVertices e ↔ G.Incident v e := by
  classical simp [endVertices, Incident]

noncomputable def coveredVertices [Fintype E] {C : Type*} (c : E → C) (X : Finset V)
    (i : C) : Finset V := by
  classical exact (G.colorClassEdges c X i).biUnion G.endVertices

theorem coveredVertices_subset [Fintype E] {C : Type*} (c : E → C) (X : Finset V) (i : C) :
    G.coveredVertices c X i ⊆ X := by
  classical
  intro v hv
  obtain ⟨e, he, ve⟩ := mem_biUnion.mp hv
  have hends := G.mem_inducedEdges.mp (G.mem_colorClassEdges.mp he).1
  rcases G.mem_endVertices.mp ve with h | h <;> rw [h]
  · exact hends.1
  · exact hends.2

/-- Internal copies of any single color occupy two distinct vertices each. -/
theorem card_coveredVertices [Fintype E] {C : Type*} {c : E → C} (hc : G.Proper c)
    (X : Finset V) (i : C) :
    (G.coveredVertices c X i).card = (G.colorClassEdges c X i).card * 2 := by
  classical
  have disj : ((G.colorClassEdges c X i : Finset E) : Set E).PairwiseDisjoint G.endVertices := by
    intro e he f hf different
    apply Finset.disjoint_left.mpr
    intro v ve vf
    exact different (hc (G.mem_endVertices.mp ve) (G.mem_endVertices.mp vf)
      ((G.mem_colorClassEdges.mp he).2.trans (G.mem_colorClassEdges.mp hf).2.symm))
  rw [coveredVertices, card_biUnion disj]
  simp [endVertices, G.loopless]

theorem card_colorClassEdges_le [Fintype E] {C : Type*} {c : E → C} (hc : G.Proper c)
    (X : Finset V) (i : C) : (G.colorClassEdges c X i).card ≤ X.card / 2 := by
  have size := card_le_card (G.coveredVertices_subset c X i)
  rw [G.card_coveredVertices hc] at size
  omega

theorem inducedEdgeCount_eq_sum [Fintype E] {C : Type*} [Fintype C] (c : E → C)
    (X : Finset V) : G.inducedEdgeCount X = ∑ i, (G.colorClassEdges c X i).card := by
  classical exact card_eq_sum_card_fiberwise fun _ _ => mem_univ _

theorem inducedEdgeCount_le_of_colorable [Fintype E] {d : ℕ} (h : G.Colorable d)
    (X : Finset V) : G.inducedEdgeCount X ≤ d * (X.card / 2) := by
  obtain ⟨c, hc⟩ := h
  calc
    G.inducedEdgeCount X = ∑ i, (G.colorClassEdges c X i).card := G.inducedEdgeCount_eq_sum c X
    _ ≤ ∑ _ : Fin d, X.card / 2 := sum_le_sum fun i _ => G.card_colorClassEdges_le hc X i
    _ = d * (X.card / 2) := by simp

theorem noOverfull_of_colorable [Fintype E] {d : ℕ} (h : G.Colorable d) :
    G.NoOverfull d := by
  rintro X ⟨s, hs⟩
  have half : 2 * (X.card / 2) = X.card - 1 := by omega
  calc
    2 * G.inducedEdgeCount X ≤ 2 * (d * (X.card / 2)) :=
      Nat.mul_le_mul_left _ (G.inducedEdgeCount_le_of_colorable h X)
    _ = d * (2 * (X.card / 2)) := by ac_rfl
    _ = d * (X.card - 1) := by rw [half]

@[simp] theorem inducedEdgeCount_univ [Fintype V] [Fintype E] :
    G.inducedEdgeCount univ = Fintype.card E := by
  classical simp [inducedEdgeCount, inducedEdges]

/-- Every labeled edge contributes exactly two distinct incidences. -/
theorem sum_degree [Fintype V] [Fintype E] : ∑ v, G.degree v = 2 * Fintype.card E := by
  classical
  calc
    ∑ v, G.degree v = ∑ v, ∑ e, if G.Incident v e then 1 else 0 := by
      simp [degree, incidentEdges]
    _ = ∑ e, ∑ v, if G.Incident v e then 1 else 0 := sum_comm
    _ = ∑ _e : E, 2 := by
      apply sum_congr rfl
      intro e _
      have ends : (univ : Finset V).filter (fun v => G.Incident v e) =
          {(G.ends e).1, (G.ends e).2} := by
        apply Finset.ext
        intro v
        constructor
        · intro hv
          exact G.mem_endVertices.mpr (Finset.mem_filter.mp hv).2
        · intro hv
          exact Finset.mem_filter.mpr ⟨mem_univ _, G.mem_endVertices.mp hv⟩
      simpa only [sum_boole, ends, Nat.cast_id] using Finset.card_pair (G.loopless e)
    _ = 2 * Fintype.card E := by simp [Nat.mul_comm]

/-- If the order were odd, its full vertex set would be overfull. -/
theorem even_order_of_regular_noOverfull [Fintype V] [Fintype E] {d : ℕ}
    (positive : 0 < d) (reg : G.Regular d) (no : G.NoOverfull d) : Even G.order := by
  classical
  by_contra h
  have ho : Odd G.order := Nat.not_even_iff_odd.mp h
  have bound := no univ (by simpa [order] using ho)
  have deg (v : V) : G.degree v = d := reg v
  have total : G.order * d = 2 * Fintype.card E := by
    simpa [order, deg] using G.sum_degree
  have capacity : G.order * d ≤ (G.order - 1) * d := by
    calc
      G.order * d = 2 * Fintype.card E := total
      _ ≤ d * (G.order - 1) := by simpa [order] using bound
      _ = (G.order - 1) * d := Nat.mul_comm _ _
  obtain ⟨s, hs⟩ := ho
  have smaller : G.order - 1 < G.order := by omega
  exact (Nat.mul_lt_mul_of_pos_right smaller positive).not_ge capacity

/-- Doubling the internal copy count counts oriented edges. Each ordered
pair of distinct vertices in the set receives at most `r` such copies. -/
theorem twice_inducedEdgeCount_le [Fintype E] {r : ℕ} (hr : G.MultiplicityLE r)
    (X : Finset V) : 2 * G.inducedEdgeCount X ≤ r * X.card * (X.card - 1) := by
  classical
  let oriented := G.inducedEdges X ×ˢ (univ : Finset Bool)
  let pair (a : E × Bool) := if a.2 then (G.ends a.1).swap else G.ends a.1
  have pair_mem (a : E × Bool) (ha : a ∈ oriented) : pair a ∈ X.offDiag := by
    rcases a with ⟨e, b⟩
    have he := G.mem_inducedEdges.mp (mem_product.mp ha).1
    cases b <;> simp [pair, he, G.loopless e, (G.loopless e).symm]
  have bound (p : V × V) :
      (oriented.filter fun a => pair a = p).card ≤ r := by
    have maps : Set.MapsTo (Prod.fst : E × Bool → E)
        (oriented.filter (fun a => pair a = p) : Set (E × Bool))
        (G.parallelEdges p.1 p.2 : Set E) := by
      rintro ⟨e, b⟩ ha
      have eq := (mem_filter.mp ha).2
      change e ∈ G.parallelEdges p.1 p.2
      simp only [parallelEdges, mem_filter, mem_univ, true_and, Joins]
      cases b
      · exact Or.inl eq
      · exact Or.inr (congrArg Prod.swap eq)
    have inj : Set.InjOn (Prod.fst : E × Bool → E)
        (oriented.filter (fun a => pair a = p) : Set (E × Bool)) := by
      rintro ⟨e, b⟩ he ⟨f, b'⟩ hf eq
      change e = f at eq
      subst f
      have same := (mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm
      cases b <;> cases b' <;> try rfl
      · exact False.elim (G.loopless e (congrArg Prod.fst same))
      · exact False.elim (G.loopless e (congrArg Prod.fst same).symm)
    exact (card_le_card_of_injOn Prod.fst maps inj).trans (hr p.1 p.2)
  calc
    2 * G.inducedEdgeCount X = oriented.card := by
      simp [inducedEdgeCount, oriented, Nat.mul_comm]
    _ = ∑ p ∈ X.offDiag, (oriented.filter fun a => pair a = p).card :=
      card_eq_sum_card_fiberwise fun a ha => pair_mem a ha
    _ ≤ ∑ _p ∈ X.offDiag, r := sum_le_sum fun p _ => bound p
    _ = X.offDiag.card * r := by simp
    _ = r * X.card * (X.card - 1) := by
      have off : X.offDiag.card = X.card * (X.card - 1) := by
        rw [offDiag_card, Nat.mul_sub, Nat.mul_one]
      rw [off]
      ac_rfl

end Multigraph

end Overfull.V64
