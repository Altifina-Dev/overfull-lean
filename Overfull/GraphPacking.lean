import Overfull.PackingConstants
import Overfull.Statements

/-! Lemma 5.4 on finite simple graphs. A triangle in the input is the set
of the three actual graph edges joining its three distinct vertices. -/

namespace Overfull.TriangleRemoval
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def triple (a b c : V) : Finset (Sym2 V) := {s(a,b), s(b,c), s(c,a)}

def GraphTriangle (t : Finset G.edgeSet) : Prop := ∃ a b c : V,
  a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ t.image Subtype.val = triple a b c

omit [Fintype V] [DecidableRel G.Adj] in
private theorem triangle_card {t : Finset G.edgeSet} (ht : GraphTriangle G t) : t.card = 3 := by
  obtain ⟨a,b,c,ab,bc,ca,eq⟩ := ht
  rw [← card_image_of_injective t Subtype.val_injective,eq]
  simp [triple,ab,bc,ca,Ne.symm ab,Ne.symm ca]

omit [Fintype V] in
private theorem vertex_set {a b c : V} {e f : Sym2 V} (ne : e ≠ f)
    (he : e ∈ triple a b c) (hf : f ∈ triple a b c) :
    e.toFinset ∪ f.toFinset = {a,b,c} := by
  simp only [triple,mem_insert,mem_singleton] at he hf
  rcases he with rfl|rfl|rfl <;> rcases hf with rfl|rfl|rfl <;> first | exact (ne rfl).elim | skip
  all_goals ext v; simp only [mem_union,Sym2.mem_toFinset,Sym2.mem_iff,mem_insert,mem_singleton]; tauto

omit [Fintype V] in
private theorem pair_mem (a b c x y : V) (ne : x ≠ y) :
    s(x,y) ∈ triple a b c ↔ x ∈ ({a,b,c}:Finset V) ∧ y ∈ ({a,b,c}:Finset V) := by
  simp only [triple,mem_insert,mem_singleton,Sym2.eq_iff]
  grind

omit [Fintype V] [DecidableRel G.Adj] in
private theorem triangles_linear {t r : Finset G.edgeSet} (ht : GraphTriangle G t) (hr : GraphTriangle G r)
    {e f : G.edgeSet} (ne : e ≠ f) (et : e ∈ t) (er : e ∈ r) (ft : f ∈ t) (fr : f ∈ r) : t = r := by
  obtain ⟨a,b,c,ab,bc,ca,tEq⟩ := ht
  obtain ⟨u,v,w,uv,vw,wu,rEq⟩ := hr
  have diff : e.val ≠ f.val := fun h => ne (Subtype.ext h)
  have left := vertex_set diff (tEq ▸ mem_image_of_mem Subtype.val et) (tEq ▸ mem_image_of_mem Subtype.val ft)
  have right := vertex_set diff (rEq ▸ mem_image_of_mem Subtype.val er) (rEq ▸ mem_image_of_mem Subtype.val fr)
  have verts := left.symm.trans right
  apply image_injective Subtype.val_injective
  rw [tEq,rEq]
  ext z
  induction z using Sym2.inductionOn with
  | _ x y =>
    by_cases neq : x = y
    · subst y
      simp only [triple,mem_insert,mem_singleton,Sym2.eq_iff]; grind
    · rw [pair_mem _ _ _ _ _ neq,pair_mem _ _ _ _ _ neq,verts]

def starEdges (v : V) : Finset G.edgeSet := univ.filter (fun e => v ∈ e.val)

private theorem star_card (v : V) : (starEdges G v).card = G.degree v := by
  have id : (starEdges G v).image Subtype.val = G.incidenceFinset v := by
    ext z
    simp [starEdges,SimpleGraph.mem_incidenceFinset]
    change _ ↔ z ∈ G.edgeSet ∧ v ∈ z
    tauto
  rw [← card_image_of_injective _ Subtype.val_injective,id,G.card_incidenceFinset_eq_degree]

private theorem star_triangle (v : V) {t : Finset G.edgeSet} (ht : GraphTriangle G t) :
    (starEdges G v ∩ t).card ≤ 2 := by
  obtain ⟨a,b,c,ab,bc,ca,eq⟩ := ht
  have outside : ∃ z ∈ t, z ∉ starEdges G v := by
    by_contra! all
    have every (z) (hz : z ∈ triple a b c) : v ∈ z := by
      rw [← eq] at hz
      obtain ⟨e,he,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp (all e he)).2
    have x := every s(a,b) (by simp [triple])
    have y := every s(b,c) (by simp [triple])
    have z := every s(c,a) (by simp [triple])
    simp only [Sym2.mem_iff] at x y z
    grind
  obtain ⟨z,hz,out⟩ := outside
  have sub : starEdges G v ∩ t ⊂ t := lt_of_le_of_ne inter_subset_right (fun h =>
    out (mem_inter.mp (by rw [h]; exact hz : z ∈ starEdges G v ∩ t)).1)
  have card := triangle_card G (t := t) ⟨a,b,c,ab,bc,ca,eq⟩
  have := card_lt_card sub
  omega

/-- Sufficiently large m, a linear vertex bound and quadratically many
edges imply a packing leaving at most 3μ m^(1−κ) edges at every vertex. -/
theorem weighted_graph_packing (a lam μ : ℝ) (ha : 0 < a) (hlam : 0 ≤ lam) (hμ : 0 < μ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (F : Finset (Finset G.edgeSet)) (w : Finset G.edgeSet → ℝ),
      (Fintype.card V : ℝ) ≤ μ*m → a*(m:ℝ)^2 ≤ G.edgeFinset.card →
      (∀ t ∈ F, GraphTriangle G t) → (∀ t ∈ F, 0 ≤ w t ∧ w t ≤ lam/m) →
      (∀ e : G.edgeSet, ∑ t ∈ F, (if e ∈ t then w t else 0) = 1) →
      ∃ P ⊆ F, (P : Set (Finset G.edgeSet)).PairwiseDisjoint id ∧
        ∀ v, ((starEdges G v \ P.biUnion id).card : ℝ) ≤ 3*μ*(m:ℝ)^(1-κ) := by
  let C := 2*(μ^2+μ)
  obtain ⟨κ,hk,m₀,h0,pack⟩ := weighted_packing a lam μ C ha hlam hμ (by dsimp [C]; positivity)
  refine ⟨κ,hk,m₀,h0,?_⟩
  intro m hm V _ _ G _ F w order dense tri weights one
  have ht : (1:ℝ) ≤ m := by exact_mod_cast (h0.trans_le hm)
  have mp : 0 < (m:ℝ) := by linarith
  rw [← G.card_edgeSet] at dense
  have pos : 0 < Fintype.card G.edgeSet := by exact_mod_cast (show (0:ℝ) < Fintype.card G.edgeSet from (by positivity : 0<a*(m:ℝ)^2).trans_le dense)
  have : Nonempty G.edgeSet := Fintype.card_pos_iff.mp pos
  have ec : (Fintype.card G.edgeSet : ℝ) ≤ (Fintype.card V : ℝ)^2 := by
    have raw := (Fintype.card_subtype_le (· ∈ G.edgeSet)).trans (Fintype.card_le_of_surjective _ (@Sym2.mk_surjective V))
    simpa [Fintype.card_prod,sq] using (show (Fintype.card G.edgeSet:ℝ) ≤ Fintype.card (V × V) by exact_mod_cast raw)
  have count : (Fintype.card ((G.edgeSet ⊕ V) × Bool) : ℝ) ≤ C*(m:ℝ)^2 := by
    simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    have q := pow_le_pow_left₀ (Nat.cast_nonneg _) order 2
    have lm := mul_le_mul_of_nonneg_right ht (show 0 ≤ μ*(m:ℝ) by positivity)
    dsimp [C]
    nlinarith only [ec,q,order,lm]
  apply pack m hm G.edgeSet V F w (starEdges G) dense count (fun t ht => triangle_card G (tri t ht)) weights
    (fun t ht r hr => triangles_linear G (tri t ht) (tri r hr)) _ _ (fun v t ht => star_triangle G v (tri t ht))
  · intro e
    simpa [weight] using one e
  · intro v
    rw [star_card]
    exact le_trans (by exact_mod_cast (G.degree_lt_card_verts v).le) order

end Overfull.TriangleRemoval
