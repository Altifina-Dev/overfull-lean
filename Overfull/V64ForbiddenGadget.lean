import Overfull.V64ForbiddenMultipartite
import Overfull.V64ForbiddenReplacementColor
import Overfull.V64SharpDeletedReplacement
import Overfull.V64SharpRegularFamily

/-! The punctured multipartite gadget is connected and offers at least
two different boundary labels of each allowed attachment color. -/

namespace Overfull.V64.ForbiddenExamples

open Finset Multigraph
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {G : Multigraph V E} {p : ℕ}

omit [Fintype V] [Fintype E] in
private theorem from_join {u v : V} {e : E} (j : G.Joins u v e) : G.Incident u e ∧ G.Incident v e := by
  rcases j with h | h <;> simp [Incident,h]

theorem punctured_connected {c : V → Fin p} (large : 2 ≤ p) (z : V)
    (parts : ∀ i, ∃ u v, u ≠ v ∧ c u = i ∧ c v = i)
    (joined : ∀ u v, c u ≠ c v → ∃ e, G.Joins u v e) :
    (G.vertexDeletion z).Connected := by
  have survivor (j : Fin p) : ∃ v, v ≠ z ∧ c v = j := by
    obtain ⟨u,v,ne,hu,hv⟩ := parts j
    by_cases h : u = z
    · exact ⟨v,h ▸ ne.symm,hv⟩
    · exact ⟨u,h,hu⟩
  apply (G.deletion_connected_iff z).mpr
  refine ⟨⟨(survivor (c z)).choose,(survivor (c z)).choose_spec.1⟩,?_⟩
  intro P along u v uz vz
  have step {a b : V} (az : a ≠ z) (bz : b ≠ z) (diff : c a ≠ c b) : P a ↔ P b := by
    obtain ⟨e,he⟩ := joined a b diff
    rcases he with h | h
    · simpa only [h] using along e (by rwa [h]) (by rwa [h])
    · exact (show P b ↔ P a by simpa only [h] using along e (by rwa [h]) (by rwa [h])).symm
  by_cases eq : c u = c v
  · obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card (α := Fin p) (by rw [Fintype.card_fin]; omega) (c u)
    obtain ⟨w,wz,hw⟩ := survivor j
    exact (step uz wz (by rw [hw]; exact Ne.symm hj)).trans (step wz vz (by rw [hw,← eq]; exact hj))
  · exact step uz vz eq

omit [Fintype V] in
theorem rich_star {c : V → Fin p} (z : V) (parts : ∀ i, ∃ u v, u ≠ v ∧ c u = i ∧ c v = i)
    (joined : ∀ u v, c u ≠ c v → ∃ e, G.Joins u v e) (j : Fin p) (ne : j ≠ c z) :
    2 ≤ (univ.filter fun e : G.incidentEdges z => c (G.otherAt z e).val = j).card := by
  have lift (x : V) (hx : c x = j) :
      ∃ e : G.incidentEdges z, (G.otherAt z e).val = x := by
    have xz : x ≠ z := fun eq => ne (hx.symm.trans (congrArg c eq))
    obtain ⟨a,ha⟩ := joined z x (by rw [hx]; exact ne.symm)
    obtain ⟨az,ax⟩ := from_join ha
    let e : G.incidentEdges z := ⟨a,G.mem_incidentEdges.mpr az⟩
    exact ⟨e,congrArg Subtype.val ((G.otherAt_eq_iff z e ⟨x,xz⟩).mpr ax)⟩
  obtain ⟨u,v,uv,hu,hv⟩ := parts j
  obtain ⟨a,ha⟩ := lift u hu
  obtain ⟨b,hb⟩ := lift v hv
  exact one_lt_card.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,(congrArg c ha).trans hu⟩,b,
    mem_filter.mpr ⟨mem_univ _,(congrArg c hb).trans hv⟩,
    fun eq => uv (ha.symm.trans ((congrArg (fun e => (G.otherAt z e).val) eq).trans hb))⟩

structure Gadget (p m d : ℕ) (r : ℕ := 1) where
  T : SharpExpansion.FiniteGraph
  z : T.Vertex
  order_eq : T.graph.order = 2*p*m
  regular : T.graph.Regular d
  factor : T.graph.OneFactorization d
  simple : T.graph.MultiplicityLE r
  connected : (T.graph.vertexDeletion z).Connected
  coloring : ∀ w : Fin p, ∃ c : T.Vertex → Fin p, T.graph.ProperVertex c ∧ c z = w ∧
    ∀ j ≠ w, 2 ≤ (univ.filter fun e : T.graph.incidentEdges z => c (T.graph.otherAt z e).val = j).card

theorem multipartite_gadget (k m : ℕ) [NeZero m] (large : 1 ≤ k) : Nonempty (Gadget (k+1) m (2*k*m)) := by
  let L := multipartite k m
  let T : SharpExpansion.FiniteGraph := { Vertex := _, Edge := _, graph := L }
  let z : T.Vertex := (none,0)
  let c (v : T.Vertex) := partColor k v.1
  obtain ⟨sz,simple,reg,factor,col,join⟩ := multipartite_data k m
  have two (j : Fin (k+1)) : ∃ u v : T.Vertex, u ≠ v ∧ c u = j ∧ c v = j := by
    obtain ⟨a,b,ab,ca,cb⟩ := two_part_vertices k j
    exact ⟨(a,0),(b,0),fun h => ab (congrArg Prod.fst h),ca,cb⟩
  have color : T.graph.ProperVertex c := col
  have joined (u v : T.Vertex) (different : c u ≠ c v) := join u v different
  refine ⟨⟨T,z,sz,reg,factor,simple,punctured_connected (by omega) z two joined,?_⟩⟩
  intro w
  let σ := Equiv.swap (c z) w
  let paint := σ ∘ c
  have origin : paint z = w := Equiv.swap_apply_left ..
  have parts (j : Fin (k+1)) : ∃ u v : T.Vertex, u ≠ v ∧ paint u = j ∧ paint v = j := by
    obtain ⟨a,b,ab,ca,cb⟩ := two (σ.symm j)
    exact ⟨a,b,ab,(congrArg σ ca).trans (σ.apply_symm_apply _),(congrArg σ cb).trans (σ.apply_symm_apply _)⟩
  refine ⟨paint,fun e => σ.injective.ne (color e),origin,?_⟩
  intro j hj
  exact rich_star z parts (fun u v h => joined u v (fun eq => h (congrArg σ eq))) j (origin ▸ hj)

end Overfull.V64.ForbiddenExamples
