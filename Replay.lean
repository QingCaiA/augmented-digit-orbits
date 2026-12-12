import Lean
import Lean.Replay
import Lean.Util.CollectAxioms

/-!
Read project declarations as data. Import only their external dependencies
into a fresh environment, then submit the project to Lean's kernel again.
Reject axioms, unsafe and partial declarations before replay. Inspect the
transitive axioms of every declaration in the reconstructed environment.
-/

open Lean

def projectModules : Array Name :=
  #[`Orbit.Basic, `Orbit.Defs, `Orbit.Tail, `Orbit.Spectrum, `Orbit.Preimage,
    `Orbit.Routing, `Orbit.Phase, `Orbit.Square, `Orbit.Happy,
    `Orbit.Periodic, `Orbit.Powers, `Orbit]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut deps : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut names : Array Name := #[]
  for mod in projectModules do
    let (data, _) ← readModuleData (← findOLean mod)
    for imp in data.imports do
      unless projectModules.contains imp.module do
        if (`Orbit).isPrefixOf imp.module then
          throw <| IO.userError s!"unlisted project import {imp.module}"
        deps := deps.push imp
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"unsupported declaration {ci.name}"
      if ci matches .axiomInfo _ then
        throw <| IO.userError s!"project axiom {ci.name}"
      if decls.contains ci.name then
        throw <| IO.userError s!"duplicate declaration {ci.name}"
      decls := decls.insert ci.name ci
      names := names.push ci.name
    IO.println s!"read {mod}  {data.constants.size} constants"
  let base ← importModules deps {} 0
  for mod in base.header.moduleNames do
    if (`Orbit).isPrefixOf mod then
      throw <| IO.userError s!"project in base environment {mod}"
  for n in names do
    if base.contains n then throw <| IO.userError s!"name already imported {n}"
  let checked ← Environment.replay decls base
  IO.println s!"kernel replay OK  {decls.size} constants"
  let permitted : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut thms := 0
  for n in names do
    let some ci := checked.find? n | throw <| IO.userError s!"missing {n}"
    let (_, state) := ((CollectAxioms.collect n).run checked).run {}
    for a in state.axioms do
      unless permitted.contains a do throw <| IO.userError s!"unexpected axiom {a} in {n}"
    if ci matches .thmInfo _ then
      thms := thms + 1
      IO.println s!"{n}  {state.axioms.toList}"
  IO.println s!"axiom audit OK  {names.size} constants, {thms} theorem constants including generated ones"
