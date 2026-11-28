import Overfull.BoundaryParityColoring
import Overfull.BoundaryStarColors

/-! Apply the signed balancing theorem to the ordinary parity targets of
the detached graph and retain the class-size bound for Hall restoration. -/

namespace Overfull.BoundaryParity

open Finset SimpleGraph PaletteBounds BalancePaletteCounts KempeSelection BoundaryStars
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj] {d : ℕ}

theorem bits {a b : ℕ} : (a:Bit)=(b:Bit) ↔ a%2=b%2 := by
  constructor
  · intro h
    simpa only [ZMod.val_natCast] using congrArg ZMod.val h
  · intro h
    apply ZMod.val_injective
    simpa only [ZMod.val_natCast] using h

private theorem positive_score (f : J.lineGraph.Coloring (Fin d)) (lab : V→Option (Fin 5)) (i : Fin 5) (c : Fin d) :
    partScore f c lab (some i) (fun _ => true) =
      (covered f (Function.Embedding.refl V) (univ.filter (fun v => lab v=some i)) c:ℤ) := by
  classical
  unfold partScore weightedCoverage covered
  simp only [sideWeight,ite_true,Function.Embedding.refl_apply,hit_iff_endpoint]
  rw [←sum_filter]
  simp only [sum_const,Int.nsmul_eq_mul,mul_one,filter_filter]
  congr 2
  ext v
  simp [and_comm]

/-- A colouring correct on all five detached labels can be balanced while
retaining those exact parities and bounding every colour class. -/
theorem balance_classes (f : J.lineGraph.Coloring (Fin d)) (lab : V→Option (Fin 5)) (U : Finset V)
    (ex : ∀ v,lab v=none ↔ v∈U) (full : ∀ v∈U,J.degree v=d) (target : Fin 5→ℕ)
    (correct : ∀ i c, (covered f (Function.Embedding.refl V) (univ.filter (fun v => lab v=some i)) c:Bit)=target i)
    {α : ℝ} (dp : 0<d) (edges : (J.edgeFinset.card:ℝ)≤α*d^2) :
    ∃ g : J.lineGraph.Coloring (Fin d),
      (∀ i c, (covered g (Function.Embedding.refl V) (univ.filter (fun v => lab v=some i)) c:Bit)=target i) ∧
      ∀ c,((colorClass g c).card:ℝ)≤α*d+5 := by
  have sat (v : V) (vu : v∈U) (c : Fin d) : hit f v c := by
    obtain ⟨w,near,paint⟩ := saturated_neighbor f (full v vu) c
    exact ⟨⟨s(v,w),near⟩,Sym2.mem_mk_left ..,paint⟩
  have ev (i c) : Even (partScore f c lab (some i) (fun _ => true)-(target i:ℤ)) := by
    rw [positive_score]
    have h := bits.mp (correct i c)
    exact ⟨((covered f (Function.Embedding.refl V) (univ.filter (fun v => lab v=some i)) c)/2:ℕ)-
      ((target i)/2:ℕ),by omega⟩
  obtain ⟨g,_,parity,size⟩ := balance_for_restoration f U lab ex sat (fun i => (target i:ℤ)) ev dp edges
  refine ⟨g,?_,by simpa using size⟩
  intro i c
  obtain ⟨x,e⟩ := parity i c
  rw [positive_score] at e
  apply bits.mpr
  omega

end Overfull.BoundaryParity
