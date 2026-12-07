import Overfull.V64PaletteTree
import Overfull.DoubleCover

/-! Transporting the prescribed palette theorem along a vertex
equivalence. The original physical edge labels are kept throughout. -/

namespace Overfull.V64.Marking

open Finset
open scoped Classical

variable {V W E I : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype I]

def relabelVertices (G : Multigraph V E) (e : V ≃ W) : Multigraph W E where
  ends f := (e (G.ends f).1, e (G.ends f).2)
  loopless f := e.injective.ne (G.loopless f)

omit [Fintype V] [Fintype W] [Fintype E] in
theorem relabel_incident (G : Multigraph V E) (e : V ≃ W) (x : V) (f : E) :
    (relabelVertices G e).Incident (e x) f ↔ G.Incident x f := by
  simp [Multigraph.Incident, relabelVertices]

omit [Fintype V] [Fintype W] in
theorem relabel_degree (G : Multigraph V E) (e : V ≃ W) (x : V) :
    (relabelVertices G e).degree (e x) = G.degree x := by
  unfold Multigraph.degree
  congr 1
  ext f
  simp [relabel_incident]

omit [Fintype V] [Fintype W] in
theorem relabel_bundle (G : Multigraph V E) (e : V ≃ W) (x y : V) :
    (relabelVertices G e).bundle s(e x,e y) = G.bundle s(x,y) := by
  ext f
  simp only [Multigraph.mem_bundle_iff, Multigraph.unorderedEnds_eq_iff_joins, Multigraph.Joins]
  obtain ⟨v,w,hw⟩ : ∃ v w, G.ends f = (v,w) := ⟨_,_,rfl⟩
  simp [relabelVertices, hw]

omit [Fintype V] [Fintype W] in
theorem relabel_support (G : Multigraph V E) (e : V ≃ W) (x y : V) :
    (relabelVertices G e).bundleSupport.Adj (e x) (e y) ↔ G.bundleSupport.Adj x y := by
  change s(e x,e y) ∈ (relabelVertices G e).bundleSupport.edgeSet ↔ s(x,y) ∈ G.bundleSupport.edgeSet
  rw [Multigraph.edge_mem_bundleSupport, Multigraph.edge_mem_bundleSupport, relabel_bundle]

omit [Fintype V] [Fintype W] in
noncomputable def relabel_heavy (G : Multigraph V E) (e : V ≃ W) (θ : ℝ) :
    heavyBundleGraph G θ ≃g heavyBundleGraph (relabelVertices G e) θ where
  toEquiv := e
  map_rel_iff' := by
    intro x y
    rw [heavyBundleGraph, heavyBundleGraph, SimpleGraph.fromEdgeSet_adj, SimpleGraph.fromEdgeSet_adj]
    change (θ ≤ (((relabelVertices G e).bundle s(e x,e y)).card : ℝ) ∧ e x ≠ e y) ↔
      (θ ≤ ((G.bundle s(x,y)).card : ℝ) ∧ x ≠ y)
    rw [relabel_bundle]
    exact and_congr_right fun _ => e.injective.ne_iff

def relabelShape (S : CoreShape V) (e : V ≃ W) : CoreShape W :=
  match S with
  | .ordinary => .ordinary
  | .bipartite A B => .bipartite (A.map e.toEmbedding) (B.map e.toEmbedding)

theorem relabel_size (S : CoreShape V) (e : V ≃ W) : (relabelShape S e).size = S.size := by
  cases S with
  | ordinary => exact (Fintype.card_congr e).symm
  | bipartite A B => simp [relabelShape, CoreShape.size]

omit [Fintype V] [Fintype W] in
theorem relabel_admissible (S : CoreShape V) (e : V ≃ W) (x y : V) :
    (relabelShape S e).admissible (e x) (e y) ↔ S.admissible x y := by
  cases S <;> simp [relabelShape, CoreShape.admissible]

theorem relabel_fits (G : Multigraph V E) (S : CoreShape V) (e : V ≃ W) (h : S.fits G.bundleSupport) :
    (relabelShape S e).fits (relabelVertices G e).bundleSupport := by
  cases S with
  | ordinary => trivial
  | bipartite A B =>
    obtain ⟨dis, covers, across⟩ := h
    refine ⟨by simpa using dis, ?_, ?_⟩
    · rw [← map_union, covers]
      simp
    · intro u v edge
      obtain ⟨x,rfl⟩ := e.surjective u
      obtain ⟨y,rfl⟩ := e.surjective v
      simpa using across x y ((relabel_support G e x y).mp edge)

omit [Fintype V] [Fintype W] [Fintype I] in
private theorem transported_column (e : V ≃ W) (P : V → Finset I) (T : Finset V) (i : I) :
    ((T.map e.toEmbedding).filter (fun x => i ∈ P (e.symm x))).card = (T.filter (fun x => i ∈ P x)).card := by
  have eq : (T.map e.toEmbedding).filter (fun x => i ∈ P (e.symm x)) =
      (T.filter (fun x => i ∈ P x)).map e.toEmbedding := by
    ext w
    obtain ⟨x,rfl⟩ := e.surjective w
    simp
  rw [eq, card_map]

omit [Fintype I] in
theorem relabel_columns (e : V ≃ W) (S : CoreShape V) (P : V → Finset I) (ε : ℝ)
    (bal : balancedColumns P S) (miss : columnMissing S P ε) :
    balancedColumns (P ∘ e.symm) (relabelShape S e) ∧ columnMissing (relabelShape S e) (P ∘ e.symm) ε := by
  have universal (i : I) :
      (univ.filter (fun x => i ∈ P (e.symm x))).card = (univ.filter (fun x => i ∈ P x)).card := by
    simpa using transported_column e P univ i
  cases S with
  | ordinary =>
    constructor <;> intro i
    · exact (universal i).symm ▸ bal i
    · have h : ((Fintype.card V - (univ.filter (fun x => i ∈ P x)).card : ℕ) : ℝ) ≤
          ε * ((Fintype.card V : ℕ) : ℝ) := miss i
      have cardEq : Fintype.card W = Fintype.card V := (Fintype.card_congr e).symm
      change ((Fintype.card W - (univ.filter (fun x => i ∈ (P ∘ e.symm) x)).card : ℕ) : ℝ) ≤
        ε * ((Fintype.card W : ℕ) : ℝ)
      simp only [Function.comp_apply, universal, cardEq]
      exact h
  | bipartite A B =>
    constructor <;> intro i
    · simpa only [relabelShape, Function.comp_apply, transported_column] using bal i
    · simpa only [relabelShape, Function.comp_apply, transported_column, card_map, CoreShape.size] using miss i

end Overfull.V64.Marking
