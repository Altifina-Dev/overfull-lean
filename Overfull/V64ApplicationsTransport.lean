import Overfull.V64VertexDeletion
import Mathlib.Data.Sym.Sym2

/-! Comparing multigraphs by bundle multiplicity gives an injection of
actual edge labels, even if the labels and endpoint orientations differ. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E F : Type*} (G : Overfull.V64.Multigraph V E) (H : Overfull.V64.Multigraph V F)

def unorderedEnds (e : E) : Sym2 V := s((G.ends e).1, (G.ends e).2)

theorem incident_iff_mem_unorderedEnds {v : V} {e : E} :
    G.Incident v e ↔ v ∈ G.unorderedEnds e := Sym2.mem_iff.symm

theorem unorderedEnds_eq_iff_joins {u v : V} {e : E} :
    G.unorderedEnds e = s(u,v) ↔ G.Joins u v e := by
  rw [unorderedEnds, Sym2.eq_iff]
  obtain ⟨x,y,h⟩ : ∃ x y, G.ends e = (x,y) := ⟨_,_,rfl⟩
  simp [Joins, h, Prod.mk.injEq]

noncomputable def bundle [Fintype E] (p : Sym2 V) : Finset E :=
  univ.filter fun e => G.unorderedEnds e = p

theorem bundle_mk [Fintype E] (u v : V) : G.bundle s(u,v) = G.parallelEdges u v := by
  ext e
  simp [bundle, parallelEdges, G.unorderedEnds_eq_iff_joins]

/-- Every label embeds in the corresponding (possibly larger) bundle of H. -/
theorem exists_copy_embedding_of_multiplicity_le [Fintype E] [Fintype F]
    (cap : ∀ u v, G.multiplicity u v ≤ H.multiplicity u v) :
    ∃ f : E ↪ F, ∀ e, H.unorderedEnds (f e) = G.unorderedEnds e := by
  classical
  have size (p : Sym2 V) : (G.bundle p).card ≤ (H.bundle p).card := by
    induction p using Sym2.inductionOn with
    | _ u v => simpa only [bundle_mk, multiplicity] using cap u v
  let localMap (p : Sym2 V) : G.bundle p ↪ H.bundle p :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_coe] using size p))
  let f (e : E) : F := (localMap (G.unorderedEnds e)
    ⟨e, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩).val
  have same (e : E) : H.unorderedEnds (f e) = G.unorderedEnds e :=
    (mem_filter.mp (localMap (G.unorderedEnds e) ⟨e,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩).property).2
  have inj : Function.Injective f := by
    intro e e' eq
    have key : G.unorderedEnds e = G.unorderedEnds e' :=
      (same e).symm.trans ((congrArg H.unorderedEnds eq).trans (same e'))
    let a : G.bundle (G.unorderedEnds e) := ⟨e,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    let b : G.bundle (G.unorderedEnds e) := ⟨e',mem_filter.mpr ⟨mem_univ _,key.symm⟩⟩
    have independent (p q : Sym2 V) (equal : p = q) (x : E)
        (hx : x ∈ G.bundle p) (hx' : x ∈ G.bundle q) :
        (localMap p ⟨x,hx⟩).val = (localMap q ⟨x,hx'⟩).val := by
      subst q
      rfl
    have atB : f e' = (localMap _ b).val := independent _ _ key.symm _ _ _
    have mapped : localMap _ a = localMap _ b := Subtype.ext (eq.trans atB)
    exact congrArg Subtype.val ((localMap _).injective mapped)
  exact ⟨⟨f,inj⟩,same⟩

theorem colorable_of_multiplicity_le [Fintype E] [Fintype F] {d : ℕ}
    (cap : ∀ u v, G.multiplicity u v ≤ H.multiplicity u v) (colorable : H.Colorable d) :
    G.Colorable d := by
  obtain ⟨f, ends⟩ := G.exists_copy_embedding_of_multiplicity_le H cap
  obtain ⟨c, hc⟩ := colorable
  have incident {v : V} {e : E} (he : G.Incident v e) : H.Incident v (f e) := by
    rw [H.incident_iff_mem_unorderedEnds, ends]
    exact G.incident_iff_mem_unorderedEnds.mp he
  exact ⟨fun e => c (f e), by
    intro v e e' he he' same
    exact f.injective (hc (incident he) (incident he') same)⟩

theorem colorable_iff_of_multiplicity_eq [Fintype E] [Fintype F] {d : ℕ}
    (eq : ∀ u v, G.multiplicity u v = H.multiplicity u v) :
    G.Colorable d ↔ H.Colorable d :=
  ⟨H.colorable_of_multiplicity_le G (fun u v => (eq u v).ge),
   G.colorable_of_multiplicity_le H (fun u v => (eq u v).le)⟩

end Overfull.V64.Multigraph
