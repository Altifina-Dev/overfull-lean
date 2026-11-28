import Overfull.ExteriorCores
import Overfull.BalancePaletteCounts

/-! The parts of the completed exterior graph: exceptional originals have
no label, leaves share an unsigned label, and each native core has its own
label. The two shores of each bipartite core give opposite signs. -/

namespace Overfull.GeneralAssembly
open Finset SimpleGraph Partition KempeSelection PaletteBounds BalancePaletteCounts
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m h b : ℝ} {L : ℕ} (p : BasePartition G m h b L)

abbrev CompletedVertex (G : SimpleGraph V) [DecidableRel G.Adj] :=
  LeafVertices (fun v => G.maxDegree-G.degree v)

noncomputable def corePoints (i : Component p) : Fin (coreOrder p i) ↪ CompletedVertex G :=
  ⟨fun x => Sum.inl (insertCore p i x),fun _ _ eq => (insertCore p i).injective (Sum.inl.inj eq)⟩

noncomputable def completedTag : CompletedVertex G → Option (Option (Component p))
  | .inl v => (part p v).map (fun j => some ((Fintype.equivFin (Component p)).symm j))
  | .inr _ => some none

theorem completedTag_core (i : Component p) (x : Fin (coreOrder p i)) :
    completedTag p (corePoints p i x)=some (some i) := by
  change (part p (insertCore p i x)).map _=_
  simp [tag_insert]

theorem tag_image (i : Component p) (v : CompletedVertex G) :
    completedTag p v=some (some i) ↔ v ∈ (univ : Finset (Fin (coreOrder p i))).map (corePoints p i) := by
  constructor
  · intro eq
    cases v with
    | inr w => simp [completedTag] at eq
    | inl w =>
      have tag : part p w=some (Fintype.equivFin (Component p) i) := by
        cases old : part p w with
        | none => simp [completedTag,old] at eq
        | some j =>
          have e : (Fintype.equivFin (Component p)).symm j=i := by simpa [completedTag,old] using eq
          rw [← e,(Fintype.equivFin (Component p)).apply_symm_apply]
      obtain ⟨x,rfl⟩ := tag_has_point p tag
      exact mem_map.mpr ⟨x,mem_univ _,rfl⟩
  · intro hv
    obtain ⟨x,_,rfl⟩ := mem_map.mp hv
    exact completedTag_core p i x

noncomputable def completedSide (v : CompletedVertex G) : Bool :=
  decide (∃ W : p.bipartite, v ∈ (taggedSide p W false).map (corePoints p (.inr W)))

theorem sign_on_bip (W : p.bipartite) (x : Fin (coreOrder p (.inr W))) :
    completedSide p (corePoints p (.inr W) x)=true ↔ x ∈ taggedSide p W false := by
  simp only [completedSide,decide_eq_true_eq]
  constructor
  · rintro ⟨Z,hz⟩
    obtain ⟨y,hy,eq⟩ := mem_map.mp hz
    have same := owner_of_point_eq p (Sum.inl.inj eq)
    obtain rfl : Z=W := Sum.inr.inj same
    exact (corePoints p (.inr _)).injective eq ▸ hy
  · intro hx
    exact ⟨W,mem_map.mpr ⟨x,hx,rfl⟩⟩

theorem side_images (W : p.bipartite) (u : CompletedVertex G) :
    (completedTag p u=some (some (.inr W)) ∧ completedSide p u=true ↔
      u ∈ (taggedSide p W false).map (corePoints p (.inr W))) ∧
    (completedTag p u=some (some (.inr W)) ∧ completedSide p u=false ↔
      u ∈ (taggedSide p W true).map (corePoints p (.inr W))) := by
  let i : Component p := .inr W
  have cover := shape_fits p i
  change Disjoint (taggedSide p W false) (taggedSide p W true) ∧
    taggedSide p W false ∪ taggedSide p W true=univ ∧ _ at cover
  have neg (x : Fin (coreOrder p i)) :
      completedSide p (corePoints p i x)=false ↔ x∈taggedSide p W true := by
    have all : x ∈ taggedSide p W false ∨ x ∈ taggedSide p W true :=
      mem_union.mp (cover.2.1 ▸ mem_univ x)
    have opposite : x∈taggedSide p W false → x∉taggedSide p W true := fun hx => Finset.disjoint_left.mp cover.1 hx
    have pos := sign_on_bip p W x
    change completedSide p (corePoints p i x)=true ↔ _ at pos
    cases e : completedSide p (corePoints p i x) <;> simp [e] at pos ⊢ <;> tauto
  have imageSide (boo : Bool) (T : Finset (Fin (coreOrder p i)))
      (side : ∀ x, completedSide p (corePoints p i x)=boo ↔ x∈T) :
      completedTag p u=some (some i) ∧ completedSide p u=boo ↔ u∈T.map (corePoints p i) := by
    constructor
    · rintro ⟨hi,hb⟩
      obtain ⟨x,_,rfl⟩ := mem_map.mp ((tag_image p i u).mp hi)
      exact mem_map.mpr ⟨x,(side x).mp hb,rfl⟩
    · intro hu
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
      exact ⟨completedTag_core p i x,(side x).mpr hx⟩
  exact ⟨imageSide _ _ (sign_on_bip p W),imageSide _ _ neg⟩

theorem native_plain (f : (nativeCompleted p).lineGraph.Coloring (Fin G.maxDegree))
    (i : Component p) (c : Fin G.maxDegree) :
    partScore f c (completedTag p) (some (some i)) (fun _ => true) =
      (covered f (corePoints p i) univ c : ℤ) :=
  score_of_image f (corePoints p i) univ _ _ (tag_image p i) c

theorem native_score (f : (nativeCompleted p).lineGraph.Coloring (Fin G.maxDegree))
    (W : p.bipartite) (c : Fin G.maxDegree) :
    partScore f c (completedTag p) (some (some (.inr W))) (completedSide p) =
      (covered f (corePoints p (.inr W)) (taggedSide p W false) c : ℤ) -
       covered f (corePoints p (.inr W)) (taggedSide p W true) c :=
  score_of_side_images f _ _ _ _ _ _ (fun u => (side_images p W u).1) (fun u => (side_images p W u).2) c

theorem native_saturated (f : (nativeCompleted p).lineGraph.Coloring (Fin G.maxDegree))
    {u : CompletedVertex G} (none : completedTag p u=none) (c : Fin G.maxDegree) : hit f u c := by
  cases u with
  | inr _ => contradiction
  | inl v =>
    have tag : part p v=Option.none := by
      cases e : part p v <;> simp [completedTag,e] at none ⊢
    apply (hit_iff_endpoint f _ c).mpr
    apply (mem_endpoints f _ c).mpr
    have zero := card_missingColors _ f (.inl v)
    rw [completed_degree_outside p tag,tsub_self,card_eq_zero] at zero
    simp [zero]

end Overfull.GeneralAssembly
