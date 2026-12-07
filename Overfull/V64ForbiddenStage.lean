import Overfull.V64ForbiddenGadgetPairing
import Overfull.V64SharpBundleCover
import Overfull.V64ReplacementShores

/-! Replace the outer vertices of the heavy-spoke Petersen multigraph,
preserving the p-vertex-coloring, its perfect matching double cover,
its nonfactorizability, and connectivity after any remaining outer
vertex is deleted. -/

namespace Overfull.V64.ForbiddenExamples

open Finset Multigraph SharpExpansion PetersenWeights
open scoped Classical

structure Stage (n t d p : ℕ) (r : ℕ := 1) where
  T : FiniteGraph
  X : Finset T.Vertex
  size : X.card = t
  order_eq : T.graph.order = n
  regular : T.graph.Regular d
  connected : T.graph.Connected
  delete_connected : ∀ x ∈ X, (T.graph.vertexDeletion x).Connected
  cover : T.graph.PerfectMatchingCover 2 (2*d)
  bad : ¬ T.graph.Colorable d
  simple_away : CoversHeavy T.graph r X
  spoke : ∀ x ∈ X, ∃ w ∉ X, d-2 ≤ T.graph.multiplicity x w
  color : T.Vertex → Fin p
  proper : T.graph.ProperVertex color

private def pcolor (v : PetersenVertex) : Fin 5 := if v.1 then v.2+1 else v.2

private theorem colors_differ : ∀ i : Slot, pcolor (PetersenWeights.ends i).1 ≠ pcolor (PetersenWeights.ends i).2 := by decide

private def spokeSlot : Fin 5 → Slot := ![10,11,12,13,14]

private theorem spoke_size (d : ℕ) (large : 3 ≤ d) (i : Fin 5) :
    (SharpPetersen.graph (SharpPetersen.spokeWeights d)).multiplicity (false,i) (true,i) = d-2 := by
  let c := SharpPetersen.spokeWeights d
  have eq := ((SharpPetersen.layout c).weight_eq_multiplicity (spokeSlot i)).symm.trans (SharpPetersen.weight c _)
  have pair := (show ∀ i : Fin 5, PetersenWeights.ends (spokeSlot i) = ((false,i),(true,i)) by decide) i
  rw [pair] at eq
  apply eq.trans
  have lookup := (show ∀ i : Fin 5, (rows (spokeSlot i)).2 = 5 ∧ (rows (spokeSlot i)).1 ≠ 5 by decide) i
  simp [c,SharpPetersen.copies,SharpPetersen.spokeWeights,lookup.1,lookup.2]
  omega

theorem start_stage {d p : ℕ} (large : 3 ≤ d) (enough : 5 ≤ p) : Nonempty (Stage 10 5 d p) := by
  let c := SharpPetersen.spokeWeights d
  let R := SharpPetersen.graph c
  let T : FiniteGraph := { Vertex := PetersenVertex, Edge := SharpPetersen.Edge c, graph := R }
  let X := (univ : Finset (Fin 5)).image (fun i => (false,i))
  let paint (v : T.Vertex) := (pcolor v).castLE enough
  have count : X.card = 5 := by
    have inj : Function.Injective (fun i : Fin 5 => (false,i)) := fun _ _ h => congrArg Prod.snd h
    simp [X,card_image_of_injective _ inj]
  have rd := SharpPetersen.spokeDegree large
  have χ := (SharpPetersen.chromaticIndex c).trans (congrArg (·+1) rd)
  refine ⟨⟨T,X,count,by change Fintype.card PetersenVertex = 10; decide,rd ▸ SharpPetersen.regular c,SharpPetersen.connected c,
    fun x _ => SharpPetersen.deletionConnected c x,rd ▸ SharpPetersen.doubleCover c,?_,?_,?_,paint,?_⟩⟩
  · intro h
    have le : R.chromaticIndex ≤ d := R.chromaticIndex_le_of_colorable h
    change R.chromaticIndex = d+1 at χ
    omega
  · intro u v high
    obtain ⟨i,h | h⟩ := SharpPetersen.heavy_spoke d u v high
    · exact Or.inl (mem_image.mpr ⟨i,mem_univ _,h.1.symm⟩)
    · exact Or.inr (mem_image.mpr ⟨i,mem_univ _,h.2.symm⟩)
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨(true,i),fun hit => by obtain ⟨j,_,eq⟩ := mem_image.mp hit; exact Bool.false_ne_true (congrArg Prod.fst eq),
      (spoke_size d large i).symm.le⟩
  · intro e eq
    exact colors_differ e.1 (Fin.ext (congrArg (fun x : Fin p => x.val) eq))

theorem replace_stage_cap {n t d p m r : ℕ} (S : Stage n (t+1) d p r) (L : Gadget p m d r)
    (dp : 0 < d) (large : 4 ≤ p) (sz : 2 ≤ 2*p*m) : Nonempty (Stage (n+(2*p*m-2)) t d p r) := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.X.card by rw [S.size]; omega)
  obtain ⟨w,away,spoke⟩ := S.spoke x hx
  obtain ⟨σ,paint,proper⟩ := L.pair (x := x) (w := w) S.regular large S.color S.proper (fun eq => away (eq ▸ hx)) spoke
  let R := S.T.graph
  let U := S.T.replaced L.T.graph x L.z σ
  let H := U.graph
  let Y := replacementLiftsSet x L.z (S.X.erase x)
  have order := R.order_replaceVertex L.T.graph x L.z σ
  rw [S.order_eq,L.order_eq] at order
  have ycount : Y.card = t := (card_replacementLiftsSet x L.z _ (notMem_erase x S.X)).trans
    (Nat.succ.inj ((card_erase_add_one hx).trans S.size))
  have inY (u : {v : S.T.Vertex // v ≠ x}) : Sum.inl u ∈ Y ↔ u.val ∈ S.X :=
    (inl_mem_replacementLiftsSet ..).trans ⟨fun h => (mem_erase.mp h).2,fun h => mem_erase.mpr ⟨u.property,h⟩⟩
  refine ⟨⟨U,Y,ycount,order.trans (by omega),R.regular_replaceVertex L.T.graph x L.z σ S.regular L.regular,
    R.connected_replaceVertex L.T.graph x L.z σ S.connected L.connected,?_,
    R.perfectMatchingCover_replaceVertex L.T.graph x L.z σ S.cover L.factor,
    fun h => S.bad (R.colorable_of_replaceVertex L.T.graph x L.z σ dp L.factor h),?_,?_,paint,proper⟩⟩
  · rintro (a | a) ha
    · exact R.connected_delete_old_replaceVertex L.T.graph x L.z σ a (S.delete_connected _ ((inY _).mp ha)) L.connected
    · exact (inr_notMem_replacementLiftsSet x L.z (S.X.erase x) a ha).elim
  · rintro (a | a) (b | b) high
    · change r < (R.replaceVertex L.T.graph x L.z σ).multiplicity (.inl a) (.inl b) at high
      rw [R.multiplicity_replaceVertex_left] at high
      exact (S.simple_away _ _ high).imp (inY a).mpr (inY b).mpr
    · exact (high.not_ge ((R.multiplicity_replaceVertex_cross L.T.graph x L.z σ a b).trans (L.simple _ _))).elim
    · have eq := swap_multiplicity H (.inr a) (.inl b)
      exact (high.not_ge (eq.le.trans ((R.multiplicity_replaceVertex_cross L.T.graph x L.z σ b a).trans (L.simple _ _)))).elim
    · exact (high.not_ge ((R.multiplicity_replaceVertex_right L.T.graph x L.z σ a b).le.trans (L.simple _ _))).elim
  · rintro (a | a) ha
    · obtain ⟨u,ux,heavy⟩ := S.spoke a.val ((inY a).mp ha)
      let b : {v : S.T.Vertex // v ≠ x} := ⟨u,fun eq => ux (eq ▸ hx)⟩
      exact ⟨.inl b,fun h => ux ((inY b).mp h),heavy.trans_eq (R.multiplicity_replaceVertex_left L.T.graph x L.z σ a b).symm⟩
    · exact (inr_notMem_replacementLiftsSet x L.z (S.X.erase x) a ha).elim

theorem replace_stage {n t d p m : ℕ} (S : Stage n (t+1) d p) (L : Gadget p m d)
    (dp : 0 < d) (large : 4 ≤ p) (sz : 2 ≤ 2*p*m) : Nonempty (Stage (n+(2*p*m-2)) t d p) :=
  replace_stage_cap S L dp large sz

theorem start_stage_cap {d p r : ℕ} (rp : 0 < r) (large : 3 ≤ d) (enough : 5 ≤ p) :
    Nonempty (Stage 10 5 d p r) := by
  obtain ⟨S⟩ := start_stage large enough
  exact ⟨⟨S.T,S.X,S.size,S.order_eq,S.regular,S.connected,S.delete_connected,S.cover,S.bad,
    fun u v high => S.simple_away u v (by omega),S.spoke,S.color,S.proper⟩⟩

end Overfull.V64.ForbiddenExamples
