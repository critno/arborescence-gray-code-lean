#!/usr/bin/env python3
"""Rebuild every module in this directory in a fresh, empty Lean path.
No old oleans, no Mathlib checkout, no package manager or networking needed.
"""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

os.chdir(Path(__file__).resolve().parent)
sources = {p.stem: p for p in sorted(Path('.').glob('*.lean'))}
done = []
visiting = set()

def schedule(name):
    if name in done or name in ('Std', 'Lean'):
        return
    if name in visiting:
        raise ValueError('Import cycle: ' + name)
    visiting.add(name)
    s = sources[name].read_text(encoding='utf-8')
    if re.search(r'\b(sorry|admit|axiom|unsafe|sorryAx)\b', s):
        raise ValueError('Unexpected placeholder, custom axiom or unsafe declaration in ' + name)
    for dep in re.findall(r'^import\s+([.\w]+)', s, re.M):
        schedule(dep)
    visiting.remove(name)
    done.append(name)

for module in sources:
    schedule(module)
audit = r"""open Lean
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let mut count := 0
  let mut found : Array Name := #[]
  for (name,c) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[idx.toNat]!
    if !knuthModules.contains modName then continue
    if let .thmInfo _ := c then
      count := count + 1
      let axs ← collectAxioms name
      for ax in axs do
        if ![ `propext, `Classical.choice, `Quot.sound ].contains ax then
          throwError "disallowed axiom: {name} depends on {ax}"
        if !found.contains ax then found := found.push ax
  if count = 0 then throwError "no theorems found"
  logInfo m!"AUDIT OK: {count} theorem declarations, used axioms: {found}"
"""
with tempfile.TemporaryDirectory(prefix='knuth-lean-') as out:
    env = dict(os.environ, LEAN_PATH=out)
    def run(*args, stdin=None):
        proc = subprocess.run(['lean', *args], env=env, text=True, encoding='utf-8',
                              input=stdin, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(proc.stdout, end='', flush=True)
        if proc.returncode or 'sorryAx' in proc.stdout or "declaration uses 'sorry'" in proc.stdout:
            sys.exit(proc.returncode or 1)
        return proc.stdout
    run('--version')
    for name in done:
        print('Compiling', name + '.lean', flush=True)
        run('-o', str(Path(out) / (name + '.olean')), name + '.lean')
    print('Auditing every theorem declaration of', len(done), 'modules', flush=True)
    src = 'import Lean\n' + ''.join('import ' + n + '\n' for n in done)
    src += 'private def knuthModules : Array Lean.Name := #[' + ','.join('`'+n for n in done) + ']\n'
    if 'AUDIT OK:' not in run('--stdin', stdin=src + audit):
        sys.exit('Missing final audit output')

