import Overfull.FiveClassTargets
import Overfull.BoundaryRecordMoves
import Overfull.FiveCorners

/-! Injecting the switch components into the five coordinates preserves
the crossing graph, retained vertex budgets and genuine cut targets. -/

namespace Overfull.BoundaryCrossing

open Finset SimpleGraph ContractCircuit BoundaryRecords KempeSelection FiveCorners
open scoped Classical

variable {V X Y B : Type} [Fintype V] [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj]
    [DecidableEq X] [DecidableEq Y] (lab : V→X) (embed : X ↪ Y)

omit [Fintype V] [DecidableRel J.Adj] [DecidableEq V] [DecidableEq X] [DecidableEq Y] in
theorem graph_coordinates : graph J (embed ∘ lab)=graph J lab := by
  ext u v
  change J.Adj u v ∧ embed (lab u)≠embed (lab v) ↔ J.Adj u v ∧ lab u≠lab v
  simp [embed.injective.eq_iff]

omit [DecidableEq V] in
theorem crossing_coordinates {d : ℕ} (f : J.lineGraph.Coloring (Fin d)) (R : Finset (Fin d)) (v : V) :
    crossingColors f (embed ∘ lab) R v=crossingColors f lab R v := by
  classical
  ext c
  simp [crossingColors,embed.injective.eq_iff]

omit [DecidableEq V] [DecidableEq X] [DecidableEq Y] in
theorem target_coordinates [Fintype B] (old : V→Option B) (map : B→X) (p : B→ℕ) (s : Y→Bool) :
    target old (embed ∘ map) (embed ∘ lab) p s=target old map lab p (s ∘ embed) := rfl

theorem class_coordinates {d : ℕ} (f : J.lineGraph.Coloring (Fin d)) (c : Fin d) (s : Y→Bool) :
    (RepairClasses.cut (system J (embed ∘ lab)) (selected J (embed ∘ lab) f {c}).val s).card%2=
      (RepairClasses.cut (system J lab) (selected J lab f {c}).val (s ∘ embed)).card%2 := by
  rw [cut_class_parity,cut_class_parity]
  rfl

omit [Fintype V] [DecidableEq V] in
private theorem move_paint {H K : SimpleGraph V} {d : ℕ} (h : H=K) (g : H.lineGraph.Coloring (Fin d)) :
    ∃ g' : K.lineGraph.Coloring (Fin d),
      (∀ e : K.edgeSet,g' e=g ⟨e.val,h.symm ▸ e.property⟩) ∧
      ∀ v c,KempeSelection.hit g' v c ↔ KempeSelection.hit g v c := by
  subst K
  exact ⟨g,fun _=>rfl,fun _ _=>Iff.rfl⟩

omit [DecidableEq V] [DecidableRel J.Adj] [DecidableEq X] [DecidableEq Y] in
theorem return_paint [Fintype B] {d : ℕ} (f : J.lineGraph.Coloring (Fin d)) (K : Finset (Fin d))
    (old : V→Option B) (map : B→X) (p : B→ℕ) (g : (graph J (embed ∘ lab)).lineGraph.Coloring (Fin d))
    (kept : ∀ e,g e∈K ↔ f (original J (embed ∘ lab) e)∈K)
    (correct : ∀ c s,((portion (embed ∘ lab) s).filter (fun v=>hit g v c)).card%2=
      target old (embed ∘ map) (embed ∘ lab) p s%2) :
    ∃ g' : (graph J lab).lineGraph.Coloring (Fin d),
      (∀ e,g' e∈K ↔ f (original J lab e)∈K) ∧
      ∀ c s,((portion lab s).filter (fun v=>hit g' v c)).card%2=target old map lab p s%2 := by
  classical
  let eq := graph_coordinates J lab embed
  obtain ⟨g',same,vertices⟩ := move_paint eq g
  refine ⟨g',fun e=>?_,?_⟩
  · rw [same]
    exact kept _
  · intro c s
    let side (y : Y) := decide (∃ x,embed x=y ∧ s x=true)
    have sameSide (x : X) : side (embed x)=s x := by cases h : s x <;> simp [side,embed.injective.eq_iff,h]
    have targets : target old (embed ∘ map) (embed ∘ lab) p side=target old map lab p s := by
      rw [target_coordinates,show side ∘ embed=s from funext sameSide]
    have shore : (portion (embed ∘ lab) side).filter (fun v=>hit g v c)=
        (portion lab s).filter (fun v=>hit g' v c) := by
      ext v
      simp [portion,sameSide,vertices]
    rw [←shore,correct,targets]

end Overfull.BoundaryCrossing
