import Overfull.V64VertexReplacement
import Overfull.V64SharpEraseTight

/-! Shore identities for iterated vertex replacement. Every old shore
avoiding the replaced vertex preserves its entire labeled interior. The
inserted shore has exactly the labels of the punctured factor graph. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V W E F : Type*} (v : V) (z : W)

noncomputable def replacementLiftsSet (X : Finset V) : Finset (ReplacementVertex v z) :=
  (X.subtype (· ≠ v)).map .inl

noncomputable def replacementBlock [Fintype W] : Finset (ReplacementVertex v z) := univ.map .inr

@[simp] theorem inl_mem_replacementLiftsSet (X : Finset V) (x : {u : V // u ≠ v}) :
    Sum.inl x ∈ replacementLiftsSet v z X ↔ x.val ∈ X := by simp [replacementLiftsSet]

@[simp] theorem inr_notMem_replacementLiftsSet (X : Finset V) (y : {w : W // w ≠ z}) :
    Sum.inr y ∉ replacementLiftsSet v z X := by simp [replacementLiftsSet]

@[simp] theorem inr_mem_replacementBlock [Fintype W] (y : {w : W // w ≠ z}) :
    Sum.inr y ∈ replacementBlock v z := by simp [replacementBlock]

@[simp] theorem inl_notMem_replacementBlock [Fintype W] (x : {u : V // u ≠ v}) :
    Sum.inl x ∉ replacementBlock v z := by simp [replacementBlock]

theorem card_replacementLiftsSet (X : Finset V) (away : v ∉ X) :
    (replacementLiftsSet v z X).card = X.card := by
  rw [replacementLiftsSet,card_map,card_subtype,filter_eq_self.mpr]
  exact fun _ hx eq => away (eq ▸ hx)

theorem card_replacementBlock [Fintype W] :
    (replacementBlock v z).card = Fintype.card W-1 := by
  simp [replacementBlock,Fintype.card_subtype_compl (· = z)]

theorem disjoint_replacementLiftsSet {X Y : Finset V} (h : Disjoint X Y) :
    Disjoint (replacementLiftsSet v z X) (replacementLiftsSet v z Y) := by
  apply disjoint_left.mpr
  rintro (x | y) hx hy
  · exact disjoint_left.mp h ((inl_mem_replacementLiftsSet ..).mp hx) ((inl_mem_replacementLiftsSet ..).mp hy)
  · exact inr_notMem_replacementLiftsSet v z X y hx

theorem disjoint_lift_block [Fintype W] (X : Finset V) :
    Disjoint (replacementLiftsSet v z X) (replacementBlock v z) := by
  apply disjoint_left.mpr
  rintro (x | y) hx hy
  · exact inl_notMem_replacementBlock v z x hy
  · exact inr_notMem_replacementLiftsSet v z X y hx

private theorem mem_lift_iff_project {X : Finset V} (away : v ∉ X) (x : ReplacementVertex v z) :
    x ∈ replacementLiftsSet v z X ↔ replacementProjection v z x ∈ X := by
  cases x <;> simp [replacementProjection,away]

private theorem project_of_mem_block [Fintype W] {x : ReplacementVertex v z} (hx : x ∈ replacementBlock v z) :
    replacementProjection v z x = v := by
  cases x <;> simp_all [replacementProjection]

variable (R : Overfull.V64.Multigraph V E) (L : Overfull.V64.Multigraph W F)
variable [Fintype W] [Fintype E] [Fintype F] (pairing : R.incidentEdges v ≃ L.incidentEdges z)
local notation "S" => R.replaceVertex L v z pairing

theorem inducedEdges_replacementLiftsSet (X : Finset V) (away : v ∉ X) :
    (S).inducedEdges (replacementLiftsSet v z X) = (R.inducedEdges X).map .inl := by
  ext e
  cases e with
  | inl e =>
    have eq := R.project_old_ends L v z pairing e
    have a := congrArg Prod.fst eq
    have b := congrArg Prod.snd eq
    simp only [Prod.map_fst,Prod.map_snd] at a b
    simp [mem_lift_iff_project v z away,a,b]
  | inr e => simp [replaceVertex]

theorem inducedEdgeCount_replacementLiftsSet (X : Finset V) (away : v ∉ X) :
    (S).inducedEdgeCount (replacementLiftsSet v z X) = R.inducedEdgeCount X := by
  simp only [inducedEdgeCount,inducedEdges_replacementLiftsSet v z R L pairing X away,card_map]

theorem tight_replacementLiftsSet {d : ℕ} {X : Finset V} (away : v ∉ X) (tight : R.Tight d X) :
    (S).Tight d (replacementLiftsSet v z X) := by
  simpa only [Tight,card_replacementLiftsSet v z X away,
    inducedEdgeCount_replacementLiftsSet v z R L pairing X away] using tight

theorem inducedEdges_replacementBlock :
    (S).inducedEdges (replacementBlock v z) =
      (univ : Finset (L.inducedEdges (univ.erase z))).map .inr := by
  ext e
  cases e with
  | inl e =>
    simp [Function.Embedding.inr]
    intro hl hr
    have eq := R.project_old_ends L v z pairing e
    have a := congrArg Prod.fst eq
    have b := congrArg Prod.snd eq
    simp only [Prod.map_fst,Prod.map_snd] at a b
    exact R.loopless e (a.symm.trans ((project_of_mem_block v z hl).trans ((project_of_mem_block v z hr).symm.trans b)))
  | inr e => simp [replaceVertex]

theorem inducedEdgeCount_replacementBlock :
    (S).inducedEdgeCount (replacementBlock v z) = L.inducedEdgeCount (univ.erase z) := by
  simp only [inducedEdgeCount,inducedEdges_replacementBlock v z R L pairing,card_map,card_univ,Fintype.card_coe]

theorem tight_replacementBlock_of_tight {d : ℕ} (tight : L.Tight d (univ.erase z)) :
    (S).Tight d (replacementBlock v z) := by
  have size : (replacementBlock v z).card = (univ.erase z).card := by simp [card_replacementBlock]
  simpa only [Tight,size,inducedEdgeCount_replacementBlock v z R L pairing] using tight

theorem tight_replacementBlock {d : ℕ} (reg : L.Regular d) (even : Even L.order) :
    (S).Tight d (replacementBlock v z) :=
  tight_replacementBlock_of_tight v z R L pairing (L.tight_erase_of_even_regular z reg even)

end Overfull.V64.Multigraph
