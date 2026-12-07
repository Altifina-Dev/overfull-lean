import Overfull.V64AttachmentBoundsCounts
import Overfull.V64ApplicationsPetersen

/-! Extend a Petersen quotient of an induced obstruction by sending all
vertices of its complement to the deleted vertex. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
variable (G : Overfull.V64.Multigraph V E) {R : Overfull.V64.Multigraph PetersenVertex F}

structure OutsideQuotient (D : ℕ) (U : Finset V) (z : PetersenVertex) where
  project : V → PetersenVertex
  singles : Finset PetersenVertex
  five : singles.card = 5
  away : z ∉ singles
  outside : vertexFiber project z = Uᶜ
  tight : ∀ a, a ≠ z → G.Tight D (vertexFiber project a)
  single : ∀ a ∈ singles, ∃ v, vertexFiber project a = {v}
  pairs : ∀ a b, a ≠ z → b ≠ z → (G.contract project).multiplicity a b = R.multiplicity a b

theorem PetersenQuotient.outsideQuotient_with_blocks {D : ℕ} {U : Finset V} {X : Fin 4 → Finset V} {z : PetersenVertex}
    (quotient : G.PetersenQuotient U X R (some z)) (tight : ∀ i, G.Tight D (X i)) :
    ∃ data : OutsideQuotient G (R := R) D U z,
      (∀ v ∈ U \ univ.biUnion X, ∃ a ∈ data.singles, vertexFiber data.project a = {v}) ∧
      ∀ a, a ≠ z → a ∈ data.singles ∨ ∃ i, vertexFiber data.project a = X i := by
  classical
  obtain ⟨π,l,blocks,rest,pairs⟩ := quotient
  let atom (a : PetersenVertex) := originalVertices U (vertexFiber π a)
  have atom_mem (a : PetersenVertex) (v : V) :
      v ∈ atom a ↔ ∃ hv : v ∈ U, π ⟨v,hv⟩ = a := by
    rw [show atom a = _ from originalVertices_fiber U π a]
    simp only [mem_filter]
    exact ⟨And.right,fun ⟨hv,h⟩ => ⟨hv,hv,h⟩⟩
  have big (i : Fin 4) : atom (l i) = X i := by
    ext v
    rw [atom_mem,(blocks i).2,mem_filter]
    exact ⟨fun ⟨hv,h⟩ => ⟨hv,hv,h⟩,And.right⟩
  have small (a : PetersenVertex) (ha : a ∉ Set.range l) :
      (atom a).card = if a = z then 0 else 1 := by
    have count := rest a ha
    rw [originalVertices_card]
    convert (show ((univ : Finset U).filter (fun v => π v = a)).card = _ from count) using 1
    · congr 1
      ext v
      simp
    · simp
  have zAway : z ∉ Set.range l := by
    rintro ⟨i,hi⟩
    exact (blocks i).1 (congrArg some hi)
  have zero : atom z = ∅ := card_eq_zero.mp (by simpa using small z zAway)
  let ρ (v : V) := if hv : v ∈ U then π ⟨v,hv⟩ else z
  have inU (v : V) (hv : v ∈ U) : ρ v = π ⟨v,hv⟩ := by simp [ρ,hv]
  have outU (v : V) (hv : v ∉ U) : ρ v = z := by simp [ρ,hv]
  have fiber (a : PetersenVertex) (ha : a ≠ z) : vertexFiber ρ a = atom a := by
    ext v
    rw [mem_vertexFiber,atom_mem]
    by_cases hv : v ∈ U <;> simp [ρ,hv,ha.symm]
  let expanded := (univ : Finset (Fin 4)).map l
  have mem_expanded (a : PetersenVertex) : a ∈ expanded ↔ a ∈ Set.range l := by simp [expanded,Set.mem_range]
  let S := (insert z expanded)ᶜ
  have memS (a : PetersenVertex) : a ∈ S ↔ a ≠ z ∧ a ∉ Set.range l := by simp [S,mem_expanded]
  have original (v : V) (hv : v ∈ U \ univ.biUnion X) : ∃ a ∈ S, vertexFiber ρ a = {v} := by
    obtain ⟨inside,unexpanded⟩ := mem_sdiff.mp hv
    let a := ρ v
    have atAtom : v ∈ atom a := (atom_mem a v).mpr ⟨inside,(inU v inside).symm⟩
    have ne : a ≠ z := by intro eq; rw [eq,zero] at atAtom; exact notMem_empty v atAtom
    have free : a ∉ Set.range l := by
      rintro ⟨i,hi⟩
      rw [← hi,big] at atAtom
      exact unexpanded (mem_biUnion.mpr ⟨i,mem_univ _,atAtom⟩)
    obtain ⟨w,only⟩ := card_eq_one.mp (by simpa [ne] using small a free)
    exact ⟨a,(memS a).mpr ⟨ne,free⟩,(fiber a ne).trans (only.trans (congrArg singleton (mem_singleton.mp (only ▸ atAtom)).symm))⟩
  have position (a : PetersenVertex) (ne : a ≠ z) : a ∈ S ∨ ∃ i, vertexFiber ρ a = X i := by
    by_cases inRange : a ∈ Set.range l
    · obtain ⟨i,rfl⟩ := inRange
      exact Or.inr ⟨i,(fiber _ ne).trans (big i)⟩
    · exact Or.inl ((memS a).mpr ⟨ne,inRange⟩)
  refine ⟨⟨ρ,S,?_,fun h => ((memS z).mp h).1 rfl,?_,?_,?_,?_⟩,original,position⟩
  · have size : expanded.card = 4 := by simp [expanded]
    have notin : z ∉ expanded := fun h => zAway ((mem_expanded z).mp h)
    rw [card_compl,card_insert_of_notMem notin,size]
    decide
  · ext v
    rw [mem_vertexFiber,mem_compl]
    refine ⟨fun h hv => notMem_empty v (zero ▸ (atom_mem z v).mpr ⟨hv,(inU v hv).symm.trans h⟩),outU v⟩
  · intro a ha
    rw [fiber a ha]
    by_cases inRange : a ∈ Set.range l
    · obtain ⟨i,rfl⟩ := inRange
      rw [big i]
      exact tight i
    · obtain ⟨v,hv⟩ := card_eq_one.mp (by simpa [ha] using small a inRange)
      rw [hv]
      exact G.tight_singleton D v
  · intro a ha
    obtain ⟨ne,out⟩ := (memS a).mp ha
    rw [fiber a ne]
    exact card_eq_one.mp (by simpa [ne] using small a out)
  · intro a b az bz
    by_cases ab : a = b
    · subst b
      rw [multiplicity_self,multiplicity_self]
    have represented := pairs a b ab (fun h => az (Option.some.inj h)) (fun h => bz (Option.some.inj h))
    trans (univ.filter fun e : E => (ρ (G.ends e).1,ρ (G.ends e).2) = (a,b) ∨
      (ρ (G.ends e).1,ρ (G.ends e).2) = (b,a)).card
    · convert G.multiplicity_contract ρ ab using 1
      · congr 2
        exact Subsingleton.elim _ _
      · congr 3
    refine Eq.trans ?_ represented
    apply congrArg card
    ext e
    rw [mem_filter,mem_filter,G.mem_inducedEdges]
    simp only [mem_univ,true_and,Prod.mk.injEq]
    by_cases ha : (G.ends e).1 ∈ U <;> by_cases hb : (G.ends e).2 ∈ U <;>
      simp [ρ,ha,hb,az.symm,bz.symm]

theorem PetersenQuotient.outsideQuotient_with_singletons {D : ℕ} {U : Finset V} {X : Fin 4 → Finset V} {z : PetersenVertex}
    (quotient : G.PetersenQuotient U X R (some z)) (tight : ∀ i, G.Tight D (X i)) :
    ∃ data : OutsideQuotient G (R := R) D U z, ∀ v ∈ U \ univ.biUnion X,
      ∃ a ∈ data.singles, vertexFiber data.project a = {v} := by
  obtain ⟨data,marks,_⟩ := quotient.outsideQuotient_with_blocks G tight
  exact ⟨data,marks⟩

theorem PetersenQuotient.outsideQuotient {D : ℕ} {U : Finset V} {X : Fin 4 → Finset V} {z : PetersenVertex}
    (quotient : G.PetersenQuotient U X R (some z)) (tight : ∀ i, G.Tight D (X i)) :
    Nonempty (OutsideQuotient G (R := R) D U z) := by
  obtain ⟨data,_⟩ := quotient.outsideQuotient_with_singletons G tight
  exact ⟨data⟩

end Overfull.V64.Multigraph
