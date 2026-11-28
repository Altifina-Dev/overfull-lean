import Overfull.CaoChenAdjacency
import Overfull.CriticalDegreeInputs

/-! The graph-theoretic donor count in the low-degree discharging step. -/
namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing CriticalDischarging
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem no_coloring (critical : Critical G) : ¬G.lineGraph.Colorable G.maxDegree :=
  (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mp critical.1).2

omit [DecidableEq V] in
theorem exists_hole (critical : Critical G) {x y : V} (xy : G.Adj x y) :
    ∃ c : PEC G (Fin G.maxDegree), Hole c x y := by
  classical
  let J := (⊤ : G.Subgraph).deleteEdges {s(x,y)}
  have lt : J<⊤ := lt_top_iff_ne_top.mpr (fun eq => by
    have still : J.Adj x y := eq.symm ▸ (show (⊤ : G.Subgraph).Adj x y from xy)
    exact still.2 (Set.mem_singleton _))
  have same : J.spanningCoe=G.deleteEdges {s(x,y)} := by
    change ((⊤ : G.Subgraph).deleteEdges _).spanningCoe=_
    rw [←Subgraph.deleteEdges_spanningCoe_eq,Subgraph.spanningCoe_top]
  let inc : (G.deleteEdges {s(x,y)}).Copy J.coe := same ▸
    (J.spanningCoeEquivCoeOfSpanning (fun _ => Set.mem_univ _)).toCopy
  obtain ⟨f⟩ := (critical.2 J lt).of_hom inc.toLineGraphEmbedding.toHom
  exact ⟨_,deleted_hole xy f⟩

omit [DecidableEq V] in
theorem has_neighbor (critical : Critical G) (x : V) : ∃ y, G.Adj x y := by
  classical
  let J : G.Subgraph := (⊤ : G.Subgraph).induce G.support
  by_contra off
  have absent : x∉G.support := fun h => off ((G.mem_support).mp h)
  have lt : J<⊤ := lt_top_iff_ne_top.mpr (fun eq => by
    have h : x∈J.verts := eq.symm ▸ (show x∈(⊤ : G.Subgraph).verts from trivial)
    exact absent h)
  let sub : (G.induce G.support) →g J.coe :=
    ⟨fun v => ⟨v.val,v.property⟩,fun {u v} adj => ⟨u.property,v.property,adj⟩⟩
  let copy : (G.induce G.support).Copy J.coe :=
    ⟨sub,fun _ _ eq => Subtype.ext (congrArg Subtype.val eq)⟩
  have colored := (critical.2 J lt).of_hom copy.toLineGraphEmbedding.toHom
  exact no_coloring G critical (colored.of_hom (supportLineIso G).symm.toHom)

theorem vizing_adjacency (critical : Critical G) {x y : V} (xy : G.Adj x y) :
    G.maxDegree+1≤G.degree y+(((G.neighborFinset x).erase y).filter
      (fun v => G.degree v=G.maxDegree)).card := by
  obtain ⟨c,hole⟩ := exists_hole G critical xy
  exact adjacency hole (no_coloring G critical) le_rfl

/-- Cao and Chen's observation (*) in §5.2. A closed neighborhood
contains at most `k-1` vertices of degree at most `k`. -/
theorem closed_low (critical : Critical G) {k : ℕ} (two : 2≤k) (large : 2*k≤G.maxDegree)
    (v : V) :
    ((insert v (G.neighborFinset v)).filter (fun w => G.degree w≤k)).card≤k-1 := by
  classical
  let L := (G.neighborFinset v).filter (fun w => G.degree w≤k)
  by_cases any : L.Nonempty
  · obtain ⟨y,hy⟩ := any
    obtain ⟨adj,low⟩ := mem_filter.mp hy
    have adj' := (G.mem_neighborFinset _ _).mp adj
    let H := ((G.neighborFinset v).erase y).filter (fun w => G.degree w=G.maxDegree)
    have a : G.maxDegree+1≤G.degree y+H.card := vizing_adjacency G critical adj'
    have dis : Disjoint H L := Finset.disjoint_left.mpr (fun _ h l => by
      have h1 := (mem_filter.mp h).2
      have l1 := (mem_filter.mp l).2
      omega)
    have inside : H ∪ L ⊆ G.neighborFinset v := union_subset
      ((filter_subset ..).trans (erase_subset ..)) (filter_subset ..)
    have count := card_le_card inside
    rw [card_union_of_disjoint dis,G.card_neighborFinset_eq_degree] at count
    have high : ¬G.degree v≤k := by omega
    have eq : (insert v (G.neighborFinset v)).filter (fun w => G.degree w≤k)=L := by
      simp [L,filter_insert,high]
    rw [eq]
    have maxV := G.degree_le_maxDegree v
    omega
  · have empty := not_nonempty_iff_eq_empty.mp any
    by_cases hv : G.degree v≤k
    · simp [filter_insert,hv,show (G.neighborFinset v).filter (fun w => G.degree w≤k)=∅ from empty]
      omega
    · simp [filter_insert,hv,show (G.neighborFinset v).filter (fun w => G.degree w≤k)=∅ from empty]

/-- Reduction of the remaining low-degree estimate to the radius-two
congestion conclusion for each edge whose color is missing at the low endpoint. -/
def Congestion : Prop :=
  ∀ k : ℕ, 2≤k → ∃ N : ℕ,
    ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    N≤H.maxDegree → Critical H → ∀ x y (c : PEC H (Fin H.maxDegree)), Hole c y x →
    H.degree x<k → ∀ b∈missing c x, ∀ z, c.col y z=some b → (localLow H k z).card≤2*k^2

theorem low_of_congestion (h : Congestion) : LowDegrees := by
  intro k k2
  obtain ⟨N,use⟩ := h k k2
  refine ⟨max N (2*k),?_⟩
  intro W _ _ H _ large critical x low
  obtain ⟨y,xy⟩ := has_neighbor H critical x
  obtain ⟨c,hole⟩ := exists_hole H critical xy.symm
  obtain ⟨f,fp⟩ := high_neighbors hole (no_coloring H critical) le_rfl
  have incl := card_le_card_of_injOn f (s:=univ) (t:=donors H k (2*k^2) x) (by
    intro b _
    obtain ⟨edge,ne,degree⟩ := fp b
    have bound := use W H ((le_max_left ..).trans large) critical x y c hole low b.val b.property (f b) edge
    have scale := (le_max_right N (2*k)).trans large
    exact mem_filter.mpr ⟨mem_univ _,by omega,bound,mem_filter.mpr
      ⟨mem_univ _,low,ne,Or.inr ⟨y,(c.col_adj edge).symm,xy.symm⟩⟩⟩) f.injective.injOn
  simp only [card_univ,Fintype.card_coe] at incl
  have dx := (hole.reverse c).endpoint c
  omega

end Overfull.CaoChen
