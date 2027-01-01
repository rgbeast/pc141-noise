import Lean
import Lean.Replay

/-!
# Independent kernel replay of the Wilson noise decomposition

Adapted from the TensorWightman and TensorOS verification programs
by Grigory I. Rubtsov (2026, Apache-2.0).
The replay set is the three modules listed in verification/check.sh.
Mathlib and Lean supplied by the installation form the imported base.
-/

open Lean

def loadUnit (mod : Name) : IO ModuleData := do
  let file ← findOLean mod
  let parts ← readModuleDataParts #[file, OLeanLevel.server.adjustFileName file,
    OLeanLevel.private.adjustFileName file]
  let some (data, _) := parts[2]? | throw <| IO.userError s!"Missing proof bodies for {mod}"
  unless parts.size == 3 && data.isModule do throw <| IO.userError s!"Invalid module {mod}"
  return data

def report (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def inspectClosure (env : Kernel.Environment) (roots : Array Name)
    (base : Option Kernel.Environment := none) : IO (Std.HashSet Name) := do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut used : Std.HashSet Name := {}
  let mut seen : Std.HashSet Name := {}
  let mut stack := roots
  while let some n := stack.back? do
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some fixed := base then
      if (fixed.find? n).isSome then continue
    let some d := env.find? n | throw <| IO.userError s!"Missing constant {n}"
    if d.isUnsafe || d.isPartial then throw <| IO.userError s!"Non-safe dependency {n}"
    if d matches .axiomInfo _ then
      unless allowed.contains n do throw <| IO.userError s!"Unexpected axiom {n}"
      used := used.insert n
    for name in d.getUsedConstantsAsSet do
      if !seen.contains name then stack := stack.push name
  if base.isNone then
    report s!"Axioms in the full dependency closure {allowed.filter (used.contains ·)}"
  return seen

def paths : List (Name × List Name) := [
  (`TraceOverlap.Resolve.Model.ratio,
    [`TraceOverlap.Resolve.Model.Estimates.added, `TraceOverlap.Resolve.Model.Estimates.up,
     `TraceOverlap.Resolve.Model.fee_step, `TraceOverlap.Resolve.Model.Move.strike,
     `TraceOverlap.Resolve.Model.Move.derivative, `TraceOverlap.Resolve.Model.price]),
  (`TraceOverlap.WilsonJets.Periodic.uniform,
    [`TraceOverlap.WilsonJets.Periodic.resolved, `TraceOverlap.WilsonJets.positive,
     `TraceOverlap.WilsonJets.Periodic.incidence, `TraceOverlap.WilsonJets.Periodic.simple_square,
     `TraceOverlap.WilsonJets.inv_commute, `TraceOverlap.WilsonJets.bracket,
     `TraceOverlap.WilsonJets.Face.in_jet, `TraceOverlap.WilsonJets.Box.logDeriv,
     `TraceOverlap.Resolve.Model.density, `TraceOverlap.Resolve.Model.Estimates.advance]),
  (`TraceOverlap.WilsonJets.Periodic.one_more,
    [`TraceOverlap.WilsonJets.ratio, `TraceOverlap.Resolve.Model.ratio,
     `TraceOverlap.WilsonJets.Periodic.box, `TraceOverlap.WilsonJets.product_rule,
     `TraceOverlap.WilsonJets.step_fits]),
  (`TraceOverlap.WilsonJets.Periodic.bare_formula,
    [`TraceOverlap.WilsonJets.Periodic.trace_word, `TraceOverlap.WilsonJets.wilson_at]),
  (`TraceOverlap.WilsonJets.Periodic.sampling,
    [`TraceOverlap.WilsonJets.Periodic.resolved,
     `TraceOverlap.WilsonJets.Frame.sample, `TraceOverlap.WilsonJets.Frame.cancel,
     `TraceOverlap.WilsonJets.Frame.mass, `TraceOverlap.WilsonJets.Frame.recover_mass,
     `TraceOverlap.WilsonJets.Frame.single]),
  (`TraceOverlap.WilsonJets.noise_cap, []),
  (`TraceOverlap.WilsonJets.chord_bounds, [])]

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := args.map String.toName
  unless modules == [`JetBounds, `WilsonDensity, `WilsonNoise] do
    throw <| IO.userError "Wrong replay module list"
  let mut external : Array Import := #[]
  let mut terms : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  let mut excluded := 0
  for m in modules do
    let data ← loadUnit m
    for im in data.imports do
      unless modules.contains im.module do
        unless im.module.getRoot == `Init || im.module.getRoot == `Mathlib do
          throw <| IO.userError s!"Unexpected external import {im.module}"
        if !external.any (·.module == im.module) then external := external.push im
    for decl in data.constants do
      let name := decl.name
      if (decl.isPartial || decl.isUnsafe) && name.toString.endsWith "._unsafe_rec" then
        excluded := excluded + 1
        continue
      if decl.isUnsafe || decl.isPartial || (decl matches .axiomInfo _) then
        throw <| IO.userError s!"Invalid declaration {name}"
      if let some prev := terms[name]? then
        unless prev == decl do throw <| IO.userError s!"Conflicting constants {name}"
        continue
      if decl matches .thmInfo _ then proofs := proofs + 1
      terms := terms.insert name decl
  report s!"Modules {modules.length}, declarations {terms.size}, theorem declarations {proofs}"
  report s!"Excluded {excluded} compiler-generated _unsafe_rec helpers. No axioms, unsafe or partial declarations in the replay set."
  let base := (← importModules external {} 0 (leakEnv := true) (level := .private)).toKernelEnv
  for n in terms.keys do
    if (base.find? n).isSome then throw <| IO.userError s!"Already imported {n}"
  let kernel ← base.replay terms
  discard <| inspectClosure kernel terms.keys.toArray
  for (result, expected) in paths do
    unless terms.contains result && (terms[result]! matches .thmInfo _) do
      throw <| IO.userError s!"Missing theorem {result}"
    let deps ← inspectClosure kernel #[result] (some base)
    for name in expected do
      unless terms.contains name && deps.contains name do
        throw <| IO.userError s!"Missing proof path from {result} to {name}"
    report s!"Checked {expected.length} dependencies of {result}"
  report "Kernel replay passed"
