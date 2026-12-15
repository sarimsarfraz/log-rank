#!/usr/bin/env python3
"""Diagnostic only. Apply stock Lake comparison routines to local environments.

Run after lake build. This does not exercise the isolated Linux CLI, its
export pipeline or any external kernel. Never use this as a sandbox.
"""
from hashlib import sha256
import os
from pathlib import Path
import re
from subprocess import run
from tempfile import TemporaryDirectory

from prepare_palomar import CONFIG, ROOT, trusted

# Primitive targets of the 4.36.0 Lake driver (Lake/CLI/Check.lean).
PRIMITIVES = """Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq
Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList
Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam
semiOutParam outParam""".split()

DRIVER = """
import Lean
import Lake.Check.Compare
import Lake.Check.Axioms

open Lean

def snapshot (env : Environment) (roots : Array Name) : IO LeanExport.ExportedEnv := do
  let mut records : Std.HashMap Name ConstantInfo := {}
  let mut order : Array Name := #[]
  let mut todo := roots
  while let some c := todo.back? do
    todo := todo.pop
    if records.contains c then continue
    let some ci := env.find? c | throw <| IO.userError s!"Missing dependency {c}"
    records := records.insert c ci
    order := order.push c
    for d in ci.getUsedConstantsAsSet do
      unless records.contains d do todo := todo.push d
  return { constMap := records, constOrder := order }

set_option maxHeartbeats 0 in
run_cmd do
  let thms : Array Name := __THEOREMS__
  let axiomsOk : Array Name := __AXIOMS__
  let primitives : Array Name := __PRIMITIVES__
  let roots := #[^Quot, ^Quot.mk, ^Quot.lift, ^Quot.ind] ++ thms ++ axiomsOk ++ primitives
  let a ← importModules #[{module := ^Advertised}] {} (level := .private)
  let b ← importModules #[{module := ^Solution}] {} (level := .private)
  let references ← snapshot a roots
  let proofs ← snapshot b roots
  logInfo m!"Trusted statements: {references.constMap.size} reachable constants."
  logInfo m!"Proved statements: {proofs.constMap.size} reachable constants."
  for m in a.header.moduleNames do
    unless [^Advertised, ^Init, ^Lean, ^Std, ^Lake, ^Mathlib, ^Batteries, ^Qq, ^Aesop,
            ^Plausible, ^ProofWidgets, ^LeanSearchClient, ^ImportGraph, ^Cli].contains m.getRoot do
      throwError "Unexpected module: {m}"
  logInfo m!"Trusted source imports {a.header.moduleNames.size - 1} upstream modules."
  for d in thms do
    let some (.thmInfo x) := a.find? d | throwError "Missing trusted theorem {d}"
    let some (.thmInfo y) := b.find? d | throwError "Missing solution theorem {d}"
    unless x.toConstantVal == y.toConstantVal do throwError "Wrong statement for {d}"
    logInfo m!"Matched theorem type {d}"
  for n in references.constOrder do
    if (^LogRank).isPrefixOf n && !thms.contains n then
      logInfo m!"Statement dependency {n}"
  IO.ofExcept <| Lake.Check.compareAt references proofs (thms ++ axiomsOk) #[] primitives
  logInfo "Lake.Check.compareAt passed."
  IO.ofExcept <| Lake.Check.checkAxioms proofs thms #[] axiomsOk
  logInfo "Lake.Check.checkAxioms passed."
"""


def names(xs):
    if not all(re.fullmatch(r"[A-Za-z_][A-Za-z_.0-9]*", x) for x in xs):
        raise ValueError("unexpected constant name")
    return "#[" + ", ".join("^" + x for x in xs) + "]"


def main():
    if CONFIG["definition_names"] or set(CONFIG["permitted_axioms"]) != {
        "propext", "Classical.choice", "Quot.sound"
    }:
        raise ValueError("unexpected configuration")
    program = (DRIVER.replace("__THEOREMS__", names(CONFIG["theorem_names"]))
               .replace("__AXIOMS__", names(CONFIG["permitted_axioms"]))
               .replace("__PRIMITIVES__", names(PRIMITIVES)).replace("^", chr(96)))
    statement = trusted()
    print("Trusted source SHA-256", sha256(statement.encode()).hexdigest(), flush=True)
    print("Local comparison of the export statement against the verified Solution.")
    print("The temporary name Advertised avoids the frozen module name Challenge.", flush=True)
    with TemporaryDirectory(dir=ROOT.parent, prefix="palomar-statement-") as directory:
        path = Path(directory)
        (path / "Advertised.lean").write_text(statement, encoding="utf8")
        env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=directory)
        run(["lake", "env", "lean", "--root=" + directory, "-o", str(path / "Advertised.olean"),
             str(path / "Advertised.lean")], cwd=ROOT, env=env, check=True)
        run(["lake", "env", "lean", "--stdin"], input=program, text=True, env=env, cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
