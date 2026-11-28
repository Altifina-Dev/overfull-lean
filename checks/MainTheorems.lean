import Overfull
import Lean.Util.CollectAxioms

/-! Publication check. Each named theorem must inhabit the full statement
without any proof hypotheses supplied by the caller. -/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in #[`Overfull.v60_general, `Overfull.v60_regular,
                `Overfull.v60_sharp_general, `Overfull.v60_sharp_regular] do
    if (env.find? name).isSome then
      let dependencies ← collectAxioms name
      for assumption in dependencies do
        unless allowed.contains assumption do
          throwError "Publication target {name} depends on {assumption}"

-- Target: v60_general
example : Overfull.GeneralCharacterization := Overfull.v60_general

-- Target: v60_regular
example : Overfull.RegularCharacterization := Overfull.v60_regular

-- Target: v60_sharp_general
open scoped Classical in
example : ∀ d : ℕ, 3 ≤ d →
    let n := if Even d then 4 * d + 9 else 4 * d + 5
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.maxDegree = d ∧
      G.lineGraph.chromaticNumber = (d + 1 : ℕ) ∧ Overfull.NoOddOverfull G d ∧
      2 * G.edgeFinset.card = d * (n - 1) ∧ ∃ v, G.degree v = 2 :=
  Overfull.v60_sharp_general

-- Target: v60_sharp_regular
open scoped Classical in
example : ∀ d : ℕ, 3 ≤ d →
    let n := if Even d then 5 * d + 10 else 5 * d + 5
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.IsRegularOfDegree d ∧
      G.lineGraph.chromaticNumber = (d + 1 : ℕ) ∧ Overfull.NoOddOverfull G d :=
  Overfull.v60_sharp_regular
