#!/usr/bin/env python3
"""After lake build Knuth, replay all proofs against a fresh Std environment."""
from pathlib import Path
import os
import subprocess
import sys

os.chdir(Path(__file__).resolve().parent)
names = sorted(p.stem for p in Path('.').glob('*.lean'))
source = r"""import Lean
import Explicit
import ParitySeamMulti
import TrackSwitch

open Lean
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let fresh ← importModules #[{module := `Std}] {} (trustLevel := 0)
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut cnt := 0
  let mut todo : List Name := []
  let mut mods : NameSet := {}
  for (name, c) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[idx.toNat]!
    if !localNames.contains modName then continue
    mods := mods.insert modName
    if c.isTheorem then
      cnt := cnt + 1
      todo := name :: todo
  for m in localNames do
    unless mods.contains m do throwError "module not accounted for: {m}"
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if decls.contains n || fresh.contains n then continue
    let some info := env.find? n | throwError "missing dependency: {n}"
    if info.isAxiom || info.isUnsafe || info.isPartial then
      throwError "unexpected declaration in proof closure: {n}"
    decls := decls.insert n info
    for k in info.getUsedConstantsAsSet do todo := k :: todo
    if let .inductInfo ind := info then
      todo := ind.all ++ ind.ctors ++ todo
  logInfo m!"Replaying the proof closure of {cnt} theorems."
  -- Lean keys private equation lemmas by module. Replay modules in order;
  -- discard only the elaborator's local name index at module boundaries.
  let mut checked := fresh
  let mut groups : Std.HashMap Name (Std.HashMap Name ConstantInfo) := {}
  for (n, ci) in decls do
    let some idx := env.getModuleIdxFor? n | throwError "unassigned declaration: {n}"
    let nm := env.header.moduleNames[idx.toNat]!
    let batch := groups.getD nm {}
    groups := groups.insert nm (batch.insert n ci)
  for nm in env.header.moduleNames do
    if let some batch := groups[nm]? then
      let result ← Environment.replay batch checked
      checked := Environment.ofKernelEnv result.toKernelEnv
  let kernel := checked.toKernelEnv
  for (n, _) in decls do
    unless (kernel.find? n).isSome do throwError "missing after replay: {n}"
  unless (kernel.find? `Knuth.general).isSome && (kernel.find? `Knuth.explicit_listing).isSome do
    throwError "main result absent from replay"
  logInfo m!"KERNEL REPLAY OK: {localNames.size} modules, {decls.size} declarations, {cnt} theorems"
"""
table = 'private def localNames : Array Name := #[' + ','.join('`' + n for n in names) + ']\n'
source = source.replace('open Lean\n', 'open Lean\n' + table)
env = dict(os.environ)
env.pop('LEAN_PATH', None)
proc = subprocess.run(['lake', 'env', 'lean', '--stdin'], env=env, text=True, input=source,
                      encoding='utf-8', stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
print(proc.stdout, end='')
if proc.returncode or 'KERNEL REPLAY OK:' not in proc.stdout or 'PANIC' in proc.stdout:
    sys.exit(proc.returncode or 1)

