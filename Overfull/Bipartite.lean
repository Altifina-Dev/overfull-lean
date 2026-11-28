import Overfull.BipartiteRequests
import Overfull.Palettes
import Overfull.Statements

/-! The overfull characterization for every finite bipartite host. Orient
each edge from vertex color zero to vertex color one. Using the full vertex
set for each shore of the request graph permits unequal original shores. -/

namespace Overfull

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem endpoint_bound (pick : G.edgeSet → V) (mem : ∀ e, pick e ∈ e.val) (v : V) :
    Nat.card {e // pick e = v} ≤ G.maxDegree := by
  classical
  let f (e : {e // pick e = v}) : G.incidenceSet v :=
    ⟨e.1.val, e.1.property, Eq.mp (congrArg (fun w : V => w ∈ e.1.val) e.2) (mem e.1)⟩
  have inj : Function.Injective f := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : G.incidenceSet v => z.val) h))
  calc
    _ ≤ Nat.card (G.incidenceSet v) := Nat.card_le_card_of_injective f inj
    _ = G.degree v := by rw [Nat.card_eq_fintype_card, G.card_incidenceSet_eq_degree]
    _ ≤ G.maxDegree := G.degree_le_maxDegree _

/-- Every finite graph admitting a two-coloring of its vertices admits an
edge coloring with its maximum degree many colors (König's theorem). -/
theorem edge_colorable_of_bipartite (h : G.Colorable 2) : G.lineGraph.Colorable G.maxDegree := by
  classical
  obtain ⟨C⟩ := h
  have orient (e : G.edgeSet) :
      ∃ u v, C u = 0 ∧ C v = 1 ∧ s(u,v) = e.val := by
    let u := e.val.out.1
    let v := e.val.out.2
    have eqEnds : s(u,v) = e.val := e.val.out_eq
    have adj : G.Adj u v := G.mem_edgeSet.mp (eqEnds.symm ▸ e.property)
    have different := C.valid adj
    by_cases zero : C u = 0
    · exact ⟨u, v, zero, by omega, eqEnds⟩
    · exact ⟨v, u, by omega, by omega, (Sym2.eq_swap).trans eqEnds⟩
  choose left right isLeft isRight ends using orient
  have atEnd (e : G.edgeSet) (v : V) : v ∈ e.val ↔ v = left e ∨ v = right e := by
    rw [← ends e, Sym2.mem_iff]
  obtain ⟨colors, proper⟩ := Requests.bipartite_request_coloring left right G.maxDegree rfl
    (fun v => by simpa only [Nat.card_eq_fintype_card] using
      endpoint_bound G left (fun e => (atEnd e _).mpr (Or.inl rfl)) v)
    (fun v => by simpa only [Nat.card_eq_fintype_card] using
      endpoint_bound G right (fun e => (atEnd e _).mpr (Or.inr rfl)) v)
  refine ⟨SimpleGraph.Coloring.mk colors ?_⟩
  intro a b hab equal
  obtain ⟨distinct, v, ha, hb⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hab
  apply distinct (proper a b equal ?_)
  rcases (atEnd a v).mp ha with la | ra <;> rcases (atEnd b v).mp hb with lb | rb
  · exact Or.inl (la.symm.trans lb)
  · have clash := congrArg C (la.symm.trans rb)
    simp [isLeft, isRight] at clash
  · have clash := congrArg C (ra.symm.trans lb)
    simp [isLeft, isRight] at clash
  · exact Or.inr (ra.symm.trans rb)

theorem general_characterization_bipartite (h : G.Colorable 2) :
    G.lineGraph.chromaticNumber = G.maxDegree ↔ NoOverfull G G.maxDegree := by
  exact ⟨noOverfull_of_chromaticIndex_eq_maxDegree G,
    fun _ => (chromaticIndex_eq_maxDegree_iff G).mpr (edge_colorable_of_bipartite G h)⟩

theorem regular_characterization_bipartite {d : ℕ} (h : G.Colorable 2)
    (reg : G.IsRegularOfDegree d) : OneFactorization G d ↔ NoOddOverfull G d := by
  refine ⟨noOddOverfull_of_oneFactorization G, fun _ => ?_⟩
  apply (oneFactorization_iff_colorable_of_regular G reg).mpr
  exact (edge_colorable_of_bipartite G h).mono
    (G.maxDegree_le_of_forall_degree_le d fun v => (reg v).le)

/-- The prescribed-palette conclusion holds with a common palette on any
bipartite host whose vertex degrees equal the size of that palette. -/
theorem common_palette_bipartite {C : Type*} (h : G.Colorable 2) (P : Finset C)
    (reg : G.IsRegularOfDegree P.card) :
    ∃ f : G.lineGraph.Coloring C, Realizes G (fun _ => (P : Set C)) f := by
  classical
  have colorable := (edge_colorable_of_bipartite G h).mono
    (G.maxDegree_le_of_forall_degree_le P.card fun v => (reg v).le)
  obtain ⟨f, allColors⟩ := (oneFactorization_iff_colorable_of_regular G reg).mpr colorable
  let labels : Fin P.card ≃ P := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  let use (i : Fin P.card) : C := (labels i).val
  have injective : Function.Injective use := Subtype.val_injective.comp labels.injective
  let coloring : G.lineGraph.Coloring C := SimpleGraph.Coloring.mk (fun e => use (f e))
    (fun adj same => f.valid adj (injective same))
  refine ⟨coloring, ?_⟩
  intro v c
  constructor
  · intro hc
    let target : P := ⟨c, hc⟩
    obtain ⟨edge, hit⟩ := (allColors v).surjective (labels.symm target)
    refine ⟨⟨edge.val, edge.property.1⟩, edge.property.2, ?_⟩
    change use (incidentColor G f v edge) = c
    rw [hit]
    simp [use, target]
  · rintro ⟨edge, _, rfl⟩
    exact (labels (f edge)).property

end Overfull
