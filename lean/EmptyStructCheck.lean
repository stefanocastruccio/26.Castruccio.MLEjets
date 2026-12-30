import MLEJets
import GaussianLean
import Microergodic
import AsymptoticStats
open Lean Elab Command
elab "#empty_structs" : command => do
  let env ← getEnv
  let mut tot : Nat := 0
  let mut bad : Array String := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!.toString
    if ["MLEJets","GaussianLean","Microergodic","AsymptoticStats"].any (fun p => m.startsWith p) then
      for n in env.header.moduleData[i]!.constNames do
        match env.find? n with
        | some (ConstantInfo.inductInfo v) =>
          tot := tot + 1
          for k in v.ctors do
            match env.find? k with
            | some (ConstantInfo.ctorInfo ci) =>
              if ci.numFields == 0 then bad := bad.push s!"{n} ctor {k} [{m}] structure={isStructure env n}"
            | _ => pure ()
        | _ => pure ()
  logInfo (toString tot ++ " inductive types; constructors with no fields:\n" ++ "\n".intercalate bad.toList)
#empty_structs
