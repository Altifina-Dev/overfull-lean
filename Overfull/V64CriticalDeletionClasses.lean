import Overfull.V64CriticalFactors

/-! The matching classes of a proper coloring of the deletion of a
particular physical edge. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E) (e : E)
local notation "F" => (Finset.erase (Finset.univ : Finset E) e)
local notation "J" => G.onEdges F

noncomputable def deletionClass {d : ℕ} (c : F → Fin d) (i : Fin d) : Finset E :=
  (univ.filter fun f : F => c f = i).image Subtype.val

omit [Fintype V] in
theorem mem_deletionClass {d : ℕ} {c : F → Fin d} {i : Fin d} {f : E} :
    f ∈ deletionClass e c i ↔ ∃ h : f ∈ F, c ⟨f,h⟩ = i := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact ⟨a.property,(mem_filter.mp ha).2⟩
  · rintro ⟨h,col⟩
    exact mem_image.mpr ⟨⟨f,h⟩,mem_filter.mpr ⟨mem_univ _,col⟩,rfl⟩

omit [Fintype V] in
theorem deleted_not_mem_class {d : ℕ} (c : F → Fin d) (i : Fin d) : e ∉ deletionClass e c i :=
  fun h => (mem_erase.mp ((mem_deletionClass e).mp h).choose).1 rfl

omit [Fintype V] in
theorem deletionClass_disjoint {d : ℕ} (c : F → Fin d) {i j : Fin d} (ne : i ≠ j) :
    Disjoint (deletionClass e c i) (deletionClass e c j) := by
  apply disjoint_left.mpr
  intro f h k
  obtain ⟨_,hi⟩ := (mem_deletionClass e).mp h
  obtain ⟨_,hj⟩ := (mem_deletionClass e).mp k
  exact ne (hi.symm.trans hj)

omit [Fintype V] in
theorem deletionClass_matching {d : ℕ} {c : F → Fin d} (hc : (J).Proper c) (i : Fin d) :
    G.IsMatching (deletionClass e c i) := by
  intro v f g hf hg fv gv
  obtain ⟨fF,col⟩ := (mem_deletionClass e).mp hf
  obtain ⟨gF,col'⟩ := (mem_deletionClass e).mp hg
  exact congrArg Subtype.val (@hc v ⟨f,fF⟩ ⟨g,gF⟩ fv gv (col.trans col'.symm))

theorem absent_deletionClass {d : ℕ} (c : F → Fin d) (i : Fin d) (v : V) :
    v ∈ G.uncoveredBy (deletionClass e c i) ↔ ¬ ∃ f : F, (J).Incident v f ∧ c f = i := by
  rw [G.mem_uncoveredBy]
  apply not_congr
  constructor
  · rintro ⟨f,h,fv⟩
    obtain ⟨fF,col⟩ := (mem_deletionClass e).mp h
    exact ⟨⟨f,fF⟩,fv,col⟩
  · rintro ⟨f,inc,col⟩
    exact ⟨f.val,(mem_deletionClass e).mpr ⟨f.property,col⟩,inc⟩

theorem uncovered_deletionClass {d : ℕ} (c : F → Fin d) (i : Fin d) :
    G.uncoveredBy (deletionClass e c i) = univ \ (J).coveredVertices c univ i := by
  ext v
  rw [G.absent_deletionClass,mem_sdiff]
  simp only [mem_univ,true_and]
  apply not_congr
  constructor
  · rintro ⟨f,inc,col⟩
    exact mem_biUnion.mpr ⟨f,(J).mem_colorClassEdges.mpr
      ⟨(J).mem_inducedEdges.mpr ⟨mem_univ _,mem_univ _⟩,col⟩,(J).mem_endVertices.mpr inc⟩
  · intro h
    obtain ⟨f,hf,inc⟩ := mem_biUnion.mp h
    exact ⟨f,(J).mem_endVertices.mp inc,((J).mem_colorClassEdges.mp hf).2⟩

theorem card_missing_classes {d : ℕ} {c : F → Fin d} (hc : (J).Proper c) (v : V) :
    (univ.filter fun i => v ∈ G.uncoveredBy (deletionClass e c i)).card = d-(J).degree v := by
  let used := ((J).incidentEdges v).image c
  have eq : (univ.filter fun i => v ∈ G.uncoveredBy (deletionClass e c i)) = univ \ used := by
    ext i
    simp [G.absent_deletionClass,used]
  rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  congr 1
  apply card_image_of_injOn
  intro f hf g hg same
  exact hc ((J).mem_incidentEdges.mp hf) ((J).mem_incidentEdges.mp hg) same

omit [Fintype V] in
theorem deletion_degree_at {v : V} (inc : G.Incident v e) :
    (J).degree v + 1 = G.degree v := by
  rw [G.degree_onEdges,filter_erase,degree]
  apply card_erase_add_one
  exact G.mem_incidentEdges.mpr inc

theorem disjoint_missing_at_ends {d : ℕ} {c : F → Fin d} (hc : (J).Proper c)
    (bad : ¬ G.Colorable d) (i : Fin d) (u : (G.ends e).1 ∈ G.uncoveredBy (deletionClass e c i)) :
    (G.ends e).2 ∉ G.uncoveredBy (deletionClass e c i) := by
  intro v
  apply bad
  let p (f : E) := if h : f = e then i else c ⟨f,mem_erase.mpr ⟨h,mem_univ _⟩⟩
  have fresh (x : V) (xe : G.Incident x e) (f : F) (xf : G.Incident x f.val) : c f ≠ i := by
    intro same
    have absent := xe.elim (fun h => h ▸ u) (fun h => h ▸ v)
    exact (G.absent_deletionClass e c i x).mp absent ⟨f,xf,same⟩
  refine ⟨p,?_⟩
  intro x f g xf xg same
  by_cases fe : f = e <;> by_cases ge : g = e
  · exact fe.trans ge.symm
  · subst f
    have col : c ⟨g,mem_erase.mpr ⟨ge,mem_univ _⟩⟩ = i := by simpa [p,ge] using same.symm
    exact (fresh x xf _ xg col).elim
  · subst g
    have col : c ⟨f,mem_erase.mpr ⟨fe,mem_univ _⟩⟩ = i := by simpa [p,fe] using same
    exact (fresh x xg _ xf col).elim
  · exact congrArg Subtype.val (@hc x ⟨f,mem_erase.mpr ⟨fe,mem_univ _⟩⟩
      ⟨g,mem_erase.mpr ⟨ge,mem_univ _⟩⟩ xf xg (by simpa [p,fe,ge] using same))

end Overfull.V64.Multigraph
