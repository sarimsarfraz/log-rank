module

public meta import Lean.Elab.Command

/-!
This is a test script, outside the proof import graph. Visit the declarations
in the Solution and SpecAudit libraries, including private helpers. Check
the defining module independently of any namespace attached to the constant.
-/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  -- A module's normal imports can hide private proof bodies. Load the complete
  -- environment, just as a non-module audit would, including private constants.
  let env ← importModules
    #[{ module := `Solution }, { module := `SpecAudit }, { module := `SpecAudit.FiniteOutputs }]
    {} (level := .private)
  let permitted : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  let mut extraModules : Nat := 0
  let mut extraChecked : Nat := 0
  let mut extraTheorems : Nat := 0
  let mut todo : Array Name := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    let extra := (`SpecAudit).isPrefixOf m
    if extra || m == `Solution || m == `Challenge || (`LogRank).isPrefixOf m then
      if extra then extraModules := extraModules + 1 else modules := modules + 1
      for c in data.constNames do
        let some ci := env.find? c | throwError "Missing declaration {c} in {m}"
        if ci.isAxiom then throwError "Axiom {c} in {m}"
        if ci.isUnsafe then throwError "Unsafe declaration {c} in {m}"
        if extra then
          extraChecked := extraChecked + 1
          if let .thmInfo _ := ci then extraTheorems := extraTheorems + 1
        else
          checked := checked + 1
          if let .thmInfo _ := ci then theorems := theorems + 1
        todo := todo.push c
  -- Check the union of all proof dependencies once. Traversing the private
  -- environment directly also covers helpers omitted by exported summaries.
  let mut seen : NameHashSet := {}
  let mut used : NameSet := {}
  while let some c := todo.back? do
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | throwError "Missing dependency {c}"
    if ci.isAxiom then
      unless permitted.contains c do throwError "Unexpected dependency {c}"
      used := used.insert c
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do todo := todo.push dep
  for c in permitted do
    unless used.contains c do throwError "Expected dependency {c} absent"
  if extraModules != 2 || extraTheorems < 3 then throwError "Incomplete SpecAudit library"
  logInfo m!"SpecAudit adds {extraChecked} declarations ({extraTheorems} theorems) in {extraModules} modules."
  logInfo m!"Axiom union across {seen.size} reachable constants is {used.toList}"
  if modules < 3 || theorems == 0 then throwError "No project proofs found"
  logInfo m!"Checked {checked} local declarations ({theorems} theorems, including generated ones) across {modules} modules."
