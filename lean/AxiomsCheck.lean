import GaussianLean
import MLEJets
import AsymptoticStats

/-!
# Library-wide axiom check

Run from `lean/` with `lake env lean AxiomsCheck.lean`. For every declaration defined in a module of the libraries
`GaussianLean`, `MLEJets`, `AsymptoticStats` and `Microergodic` (the modules of the companion library imported by `MLEJets`), collects the axioms it
depends on and reports any outside `propext`, `Classical.choice`, `Quot.sound` (so `sorryAx` and custom `axiom`s are
caught). Prints one summary line; fails (error) if any declaration is offending.
-/

open Lean Elab Command

def axiomCheckLibs : List Name := [`GaussianLean, `MLEJets, `Microergodic, `AsymptoticStats]

elab "#check_library_axioms" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
   unless axiomCheckLibs.any (·.isPrefixOf mod) do continue
   for n in data.constNames do
    if n.isInternal then continue
    count := count + 1
    let axs ← liftCoreM <| collectAxioms n
    for a in axs do
      unless allowed.contains a do bad := bad.push (n, a)
  if bad.isEmpty then
    logInfo m!"axiom check: {count} declarations, all depend only on propext, Classical.choice, Quot.sound"
  else
    for (n, a) in bad do logError m!"{n} depends on {a}"
    logError m!"axiom check FAILED: {bad.size} offending dependencies among {count} declarations"

#check_library_axioms
