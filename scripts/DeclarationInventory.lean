module

public meta import Lean.Elab.Command

/-!
A supplementary read-only check of the compiled private environment.
Run from lean-repo with  lake env lean scripts/DeclarationInventory.lean
All membership tests use defining modules, including generated declarations.
The additional columns characterize term dependencies rather than file imports.
-/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← importModules
    #[{ module := `Solution }, { module := `SpecAudit }, { module := `SpecAudit.FiniteOutputs }]
    {} (level := .private)
  let mut owners : NameMap Name := {}
  let mut counts : NameMap (Array Nat) := {}
  let mut mods : Array Name := #[]
  let mut total : Nat := 0
  let mut bodies : Nat := 0
  let mut generated : NameSet := {}
  let mut regularDeps : NameHashSet := {}
  let mut otherOccurrences : NameSet := {}
  let kernelEqual := fun (a b : Expr) =>
    match Kernel.isDefEq env {} a b with
    | .ok true => true
    | _ => false
  for m in env.header.moduleNames, data in env.header.moduleData do
    if m == `Solution || m == `Challenge || (`LogRank).isPrefixOf m || (`SpecAudit).isPrefixOf m then
      let mut bins : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0]
      unless data.constNames.size == data.constants.size do throwError "Count mismatch in {m}"
      for n in data.constNames, c in data.constants do
        let some canonical := env.find? n | throwError "Missing {n} in {m}"
        let some ownerIdx := env.getModuleIdxFor? n | throwError "Missing owner of {n}"
        let defining := env.header.moduleNames[ownerIdx.toNat]!
        unless n == c.name do throwError "Name mismatch {n} in {m}"
        unless canonical.type == c.type && canonical.value? true == c.value? true do
          let normalize := fun (e : Expr) =>
            e.instantiateLevelParams c.levelParams (canonical.levelParams.map Level.param)
          unless c.levelParams.length == canonical.levelParams.length &&
              kernelEqual canonical.type (normalize c.type) do
            throwError "Distinct types for {n} in {m}"
          let some v := c.value? true | throwError "Missing body for {n}"
          let some v' := canonical.value? true | throwError "Missing canonical body for {n}"
          unless kernelEqual v' (normalize v) do throwError "Distinct values of {n} in {m}"
          for d in c.getUsedConstantsAsSet do
            if !canonical.getUsedConstantsAsSet.contains d then
              otherOccurrences := otherOccurrences.insert d
          logInfo m!"DEFEQ\t{n}\t{m}\t{canonical.type == c.type}\t{canonical.value? true == c.value? true}"
        if let some first := owners.find? n then
          logInfo m!"REPEAT\t{n}\t{first}\t{m}"
        owners := owners.insert n defining
        total := total + 1
        let kind := match c with
          | .thmInfo _ => 0
          | .defnInfo _ => 1
          | .inductInfo _ => 2
          | .ctorInfo _ => 3
          | .recInfo _ => 4
          | .axiomInfo _ => 5
          | .opaqueInfo _ => 6
          | .quotInfo _ => 7
        bins := bins.set! kind (bins[kind]! + 1)
        if c.isUnsafe || kind >= 5 then
          throwError "Unexpected declaration {n} in {m}, kind {kind}"
        if c.isPartial then
          let logicalName := n.getPrefix
          unless Compiler.mkUnsafeRecName logicalName == n && kind == 1 do
            throwError "Unexpected compiler helper {n}"
          let some logical := env.find? logicalName | throwError "Missing parent of {n}"
          if logical.isUnsafe || logical.isPartial || logical.isAxiom then
            throwError "Invalid parent of {n}"
          logInfo m!"SPECIAL\t{m}\t{n}\t{logicalName}"
          generated := generated.insert n
        else
          for d in c.getUsedConstantsAsSet do
            regularDeps := regularDeps.insert d
        if c.type.hasSorry || c.type.hasFVar || c.type.hasExprMVar || c.type.hasLooseBVars then
          throwError "Open or incomplete type {n}"
        if let some v := c.value? (allowOpaque := true) then
          bodies := bodies + 1
          if v.hasSorry || v.hasFVar || v.hasExprMVar || v.hasLooseBVars then
            throwError "Open or incomplete value {n}"
          if !c.isPartial then
            let .ok actual := Kernel.check env {} v | throwError "Body check failed for {n} in {m}"
            unless kernelEqual actual c.type do throwError "Body type mismatch for {n} in {m}"
        else if kind < 2 then
          throwError "Missing value of proof or definition {n}"
      counts := counts.insert m bins
      mods := mods.push m
  for n in generated.toList do
    if regularDeps.contains n then throwError "Reference to compiler helper {n}"
  -- The registered version of a generated equation can have a different
  -- proof term from an earlier module's version. Include both sets of uses.
  let mut all := (owners.toList.map Prod.fst ++ otherOccurrences.toList).toArray
  let mut visited : NameHashSet := {}
  let mut assumptions : NameSet := {}
  while let some n := all.back? do
    all := all.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some c := env.find? n | throwError "Missing dependency {n}"
    if c.isAxiom then
      unless #[`propext, `Classical.choice, `Quot.sound].contains n do
        throwError "Unexpected dependency {n}"
      assumptions := assumptions.insert n
    for d in c.getUsedConstantsAsSet do
      unless visited.contains d do all := all.push d
  unless assumptions.toList.length == 3 do throwError "Unexpected assumption count"
  logInfo m!"CLOSURE\t{visited.size}\t{assumptions.toList}\t{otherOccurrences.toList.length}"
  let mut selected : NameMap Nat := {}
  let targets := #[Name.mkSimple "textbook_stretched_exp_log_rank", Name.mkSimple "textbook_coloring",
      `LogRank.tangent_bound, `LogRank.tangent_literal, `LogRank.tangent_zero_one,
      `LogRank.TangentAudit.Transcripts.direct, `LogRank.challenge, `LogRank.tangent_products,
      `LogRank.tangent_groups, `LogRank.tangent_finite_outputs]
  for root in targets do
    let mut todo := #[root]
    let mut seen : NameHashSet := {}
    let mut ownModules : NameHashSet := {}
    let mut ownCount : Nat := 0
    let mut ax : NameSet := {}
    while let some n := todo.back? do
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some c := env.find? n | throwError "Missing dependency {n}"
      if generated.contains n then throwError "Compiler helper {n} under {root}"
      if let some m := owners.find? n then
        ownModules := ownModules.insert m
        ownCount := ownCount + 1
        if root == `LogRank.tangent_bound then
          selected := selected.insert m ((selected.find? m).getD 0 + 1)
      if c.isAxiom then
        unless #[`propext, `Classical.choice, `Quot.sound].contains n do
          throwError "Unexpected assumption {n} under {root}"
        ax := ax.insert n
      for dep in c.getUsedConstantsAsSet do
        unless seen.contains dep do todo := todo.push dep
    unless ax.toList.length == 3 && ownCount != 0 do throwError "Unexpected root {root}"
    logInfo m!"ROOT\t{root}\t{seen.size}\t{ownCount}\t{ownModules.size}\t{ax.toList}"
  for m in mods do
    let some b := counts.find? m | throwError "Missing counts for {m}"
    let k := (selected.find? m).getD 0
    logInfo m!"MODULE\t{m}\t{b[0]!}\t{b[1]!}\t{b[2]!}\t{b[3]!}\t{b[4]!}\t{k}"
  unless mods.size == 3224 && total == 41537 do throwError "Unexpected project count"
  logInfo m!"TOTAL\t{mods.size}\t{total}\t{bodies}\t{owners.toList.length}"
