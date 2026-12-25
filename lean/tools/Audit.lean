import KAM
import Lean
import Lean.Util.CollectAxioms

/-! Check the dependencies of declarations by their defining module.
This includes helpers with private names and declarations outside namespace KAM.
This file is a checker. No proof module imports it. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let names := env.header.moduleNames
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut nDecl := 0
  let mut nMod := 0
  let mut nThm := 0
  for i in [:names.size] do
    let mod := names[i]!
    if (`KAM).isPrefixOf mod then
      nMod := nMod + 1
      let data := env.header.moduleData[i]!
      for c in data.constants do
        let deps ← collectAxioms c.name
        for ax in deps do
          unless allowed.contains ax do
            throwError "Disallowed dependency {ax} in {c.name} of module {mod}"
        if let .axiomInfo _ := c then
          throwError "New axiom {c.name} in {mod}"
        if let .thmInfo _ := c then
          nThm := nThm + 1
        nDecl := nDecl + 1
      IO.println s!"AUDITED {mod} {data.constants.size}"
  unless nMod > 1 && nThm > 0 do
    throwError "Empty audit"
  IO.println s!"PASS {nMod} modules, {nDecl} declarations, {nThm} theorem entries including auxiliaries"
