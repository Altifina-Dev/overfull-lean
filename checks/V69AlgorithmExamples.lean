import Overfull.V69RegularAlgorithm
import Overfull.V69AlgorithmParameter
import Overfull.V69QuotientColorTheorem

/-! Executable checks for all three regular-search outcomes and both
branches of the quotient-coloring algorithm on binary edge multiplicities. -/

namespace Overfull.V69.Checks
open Finset RegularAlgorithm

private def single (p : Sym2 (Fin 2)) : ℕ := if p=s(0,1) then 1 else 0

/- The one-edge graph factors. Its nontrivial separating cut has weight 1.
The general and parameterized solvers use the bounded-order branch here. -/
#guard match regularDecision single 1 0 (fun _ _ => 1) with
  | .factorization => true | _ => false
#guard Algorithm.densityChromatic 10 single 1 (fun _ => {0}) (fun _ _ => 1) = 1
#guard Algorithm.parameterDecision 10 single 1 1 (fun _ => {0}) (fun _ _ => 1)

/- In the triangle the full odd shore is deficient at degree two and
becomes feasible at degree three. Its chromatic index is three. -/
private def triangleWeights (p : Sym2 (Fin 3)) := if p.IsDiag then 0 else 1
private def triangleMinimum (d : ℕ) : Finset (Fin 3) := if d ≤ 3 then univ else {0}
#guard Algorithm.densityChromatic 10 triangleWeights 1 triangleMinimum (fun _ _ => 0) = 3
#guard !(Algorithm.parameterDecision 10 triangleWeights 2 1 triangleMinimum (fun _ _ => 0))

#guard match fromShores single 1 {({0}:Shore 2)} with
  | .factorization => true | _ => false
#guard match fromShores (fun _ => 0) 1 {({0}:Shore 2)} with
  | .oddCuts A => ({0}:Shore 2) ∈ A | _ => false

/-- Replace the outer pentagon vertices of the cubic Petersen graph by
triangles, placing their three external edges at different vertices. -/
private def tri (i : Fin 5) : Shore 20 :=
  {Fin.ofNat 20 (3*i.val),Fin.ofNat 20 (3*i.val+1),Fin.ofNat 20 (3*i.val+2)}

private def pair (x y : ℕ) : Sym2 (Fin 20) := s(Fin.ofNat 20 x,Fin.ofNat 20 y)

private def edges : Finset (Sym2 (Fin 20)) := univ.biUnion fun i : Fin 5 =>
  let a := 3*i.val
  {pair a (a+1),pair (a+1) (a+2),pair (a+2) a,pair a (3*((i.val+1)%5)+1),
   pair (a+2) (15+i.val),pair (15+i.val) (15+((i.val+2)%5))}

private def weights (p : Sym2 (Fin 20)) := if p ∈ edges then 1 else 0

#guard match fromShores weights 3 (univ.image tri) with
  | .fiveSets C => C.card = 120 | _ => false

/-- Each returned run has positive size, one copy of the input edge is
covered, and the total width equals the binary color bound. -/
private def checkQuotient (D : ℕ) : Bool :=
  match QuotientColor.solve single D 1 201 ∅ with
  | none => false
  | some L => L.all (fun w => 0 < w.2) && Intervals.copies s(0,1) L == 1 && Intervals.width L == D

#guard checkQuotient 7
#guard checkQuotient 1024

private def palette := Intervals.fit (s(2,3) : Cover.Pair 4) 1000000
  (Intervals.fit s(0,1) 700000 [((∅:Cover.Row 4),1000000)])

#guard palette.length = 2
#guard Intervals.copies s(0,1) palette = 700000
#guard Intervals.copies s(2,3) palette = 1000000
#guard Intervals.windowLoad 1 650000 100000 palette = 50000

end Overfull.V69.Checks
