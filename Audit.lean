import Overfull
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut library : Nat := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[idx]!
    let own := (`Overfull).isPrefixOf modName
    unless own || (`LeanPool.Vizing).isPrefixOf modName do continue
    if info.isAxiom then throwError "Project axiom: {name}"
    if !info.isTheorem then continue
    let assumptions ← collectAxioms name
    for assumption in assumptions do
      unless allowed.contains assumption do throwError "{name} depends on {assumption}"
    if own then checked := checked + 1 else library := library + 1
  if checked == 0 then throwError "No project theorems found"
  if library == 0 then throwError "No Vizing theorems found"
  logInfo m!"Checked the axiom dependencies of {checked} theorems declared in Overfull modules."
  logInfo m!"Checked the axiom dependencies of {library} theorems declared in LeanPool.Vizing modules."
