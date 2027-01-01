module
-- Module-system port for Palomar. Original source credits are in NOTICE.

import Lean
import all Conjectures.AiFoundations.AntipodalJumps
import all Paper.Budget
import all Paper.Frequency
import all Paper.Loss
import all Paper.Runs
import all Paper.Extrema
import all Paper.Rates



/- Walk the actual declarations of the proof modules, including private theorems.
   A missing module, empty proof module or unexpected axiom fails the command. -/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for mod in #[`Conjectures.AiFoundations.AntipodalJumps,
      `Paper.Budget, `Paper.Frequency, `Paper.Loss, `Paper.Runs,
      `Paper.Extrema, `Paper.Rates] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let mut count : Nat := 0
    for n in env.header.moduleData[idx]!.constNames do
      let some info := env.find? n | throwError "unknown declaration {n}"
      match info with
      | .axiomInfo _ => throwError "axiom declared in {mod}: {n}"
      | .thmInfo _ =>
        let deps ← collectAxioms n
        for d in deps do
          unless allowed.contains d do
            throwError "{n} depends on {d}"
        count := count + 1
        logInfo m!"{privateToUserName n} depends on axioms: {deps}"
      | _ => pure ()
    if count == 0 then throwError "no theorem declarations in {mod}"
    logInfo m!"Checked {count} theorem declarations in {mod}."
