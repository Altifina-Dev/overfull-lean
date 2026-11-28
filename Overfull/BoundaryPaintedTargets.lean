import Overfull.FiveClassTargets
import Overfull.BoundaryBalanceClasses

/-! Reading the adjusted target directly from the cut parity of each
colour of the newly painted crossing graph. -/

namespace Overfull.BoundaryCrossing

open Finset SimpleGraph ContractCircuit ColorCircuits BoundaryParity BalancePaletteCounts PaletteBounds KempeSelection
open scoped Classical

variable {V L : Type} [Fintype V] [DecidableEq V] [DecidableEq L]
    (J : SimpleGraph V) [DecidableRel J.Adj] (lab : V→L) {d : ℕ}

theorem painted_targets (g : (graph J lab).lineGraph.Coloring (Fin d)) (old : V→Option (Fin 5))
    (component : Fin 5→L) (p : Fin 5→ℕ)
    (classes : ∀ c s,((portion lab s).filter (fun v => hit g v c)).card%2=target old component lab p s%2) :
    ∀ q c,(covered g (Function.Embedding.refl _) (univ.filter (fun v=>lab v=q)) c:Bit)=
      ((univ.filter (fun x=>lab x=q ∧ old x=none)).card:Bit)+
        ∑ i∈univ.filter (fun i=>component i=q),(p i:Bit) := by
  classical
  intro q c
  let side (z : L) := decide (z=q)
  have eq := bits.mpr (classes c side)
  simpa [covered,side,portion,target,exceptions,groups,filter_filter,hit_iff_endpoint] using eq

end Overfull.BoundaryCrossing
