import FluxionalInversion
import Lean

/-!
Project-wide axiom audit.

`#audit_project` walks EVERY declaration (private and auxiliary included) defined in a
`FluxionalInversion.*` module (theorems, definitions, private helpers) and fails
if any of them depends on an axiom outside the standard whitelist.  This
catches `sorryAx`, `Lean.ofReduceBool` (from `native_decide`), and any
user-declared `axiom`, wherever they occur.
-/
open Lean Elab Command

elab "#audit_project" : command => do
  let env ← getEnv
  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for i in [0:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    unless (`FluxionalInversion).isPrefixOf modName do continue
    for name in env.header.moduleData[i]!.constNames do
      let axs ← liftCoreM (collectAxioms name)
      checked := checked + 1
      let extra := axs.filter (fun a => !ok.contains a)
      if !extra.isEmpty then bad := bad.push (name, extra)
  logInfo m!"audited {checked} project declarations"
  unless bad.isEmpty do
    for (n, a) in bad do
      logError m!"{n} depends on non-standard axioms {a}"
    throwError "axiom audit FAILED: {bad.size} declarations use non-standard axioms"

#audit_project
