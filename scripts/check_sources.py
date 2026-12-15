#!/usr/bin/env python3
"""Independent, conservative token check of every first-party Lean file and package pins."""
from collections import Counter
import argparse
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
HARNESSES = ("scripts.Audit", "scripts.DeclarationInventory", "scripts.ExactCommunication",
             "scripts.PrintStatements", "scripts.ProtocolEquivalence")
WORDS = ("sorry", "admit", "sorryAx", "axiom", "axioms", "native_decide", "implemented_by",
         "extern", "unsafe", "partial", "opaque", "csimp", "ofReduceBool", "ofReduceNat")
TOKEN = re.compile(r"\b(?:" + "|".join(WORDS) + r")\b")
DELIM = re.compile(r'/-|-/|--|"')
QUOTED = re.compile(r'"(?:[^"\\]|\\.)*"', re.S)
IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", re.M)


def active(src):
    """Remove nested block and line comments. Keep string contents for conservative scanning."""
    chunks, i, depth = [], 0, 0
    while match := DELIM.search(src, i):
        if not depth:
            chunks.append(src[i:match.start()])
        kind, i = match[0], match.end()
        if kind == '/-':
            depth += 1
        elif depth:
            if kind == '-/':
                depth -= 1
                chunks.append(' ')
        elif kind == '--':
            i = src.find('\n', i)
            if i < 0:
                i = len(src)
        elif kind == '"':
            quoted = QUOTED.match(src, match.start())
            if not quoted:
                raise ValueError("unclosed string")
            chunks.append(quoted[0])
            i = quoted.end()
        else:
            chunks.append(kind)
    if depth:
        raise ValueError("unclosed block comment")
    chunks.append(src[i:])
    return re.sub(r"(?m)^\s*#print[ \t]+axioms\b", "", ''.join(chunks))


def sources():
    raw, hits, files = Counter(), Counter(), {}
    for base, dirs, names in os.walk(ROOT):
        dirs[:] = [d for d in dirs if d not in ('.lake', '.git')]
        for name in dirs + names:
            path = Path(base, name)
            if path.is_symlink():
                raise SystemExit(f"unexpected symlink {path.relative_to(ROOT)}")
            if not name.endswith('.lean') or name in dirs:
                continue
            src = path.read_text(encoding="utf8")
            raw.update(TOKEN.findall(src))
            code = active(src)
            if path == ROOT / "SpecAudit.lean":
                # Both options must precede the first textbook declaration.
                before, marker, _ = code.partition("inductive TextbookProtocol")
                for option in ("autoImplicit", "relaxedAutoImplicit"):
                    command = rf"\bset_option\s+{option}\b"
                    if (not marker or len(re.findall(command, code)) != 1 or
                            not re.search(rf"^{command}[ \t]+false[ \t]*$", before, re.M)):
                        raise SystemExit(f"SpecAudit.lean must set {option} to false throughout")
                print("SpecAudit.lean has autoImplicit and relaxedAutoImplicit disabled.")
            if not re.match(r"^\s*module\b", code) or len(src.splitlines()) > 10_000:
                raise SystemExit(f"unexpected header or source length: {path.relative_to(ROOT)}")
            bad = TOKEN.findall(code)
            if bad:
                print(path.relative_to(ROOT), bad)
                hits.update(bad)
            files['.'.join(path.relative_to(ROOT).with_suffix('').parts)] = IMPORT.findall(code)
    print(f"{len(files)} first-party Lean files, including {len(HARNESSES)} audit scripts")
    print("Raw occurrences before filtering:", dict(sorted(raw.items())))
    print("Active tokens:", " ".join(f"{w}={hits[w]}" for w in WORDS))
    if hits:
        raise SystemExit("review the occurrences above")
    todo, seen = ['Solution', 'SpecAudit', 'SpecAudit.FiniteOutputs', *HARNESSES], set()
    while todo:
        node = todo.pop()
        if node in seen:
            continue
        seen.add(node)
        for dep in files[node]:
            if dep in files:
                todo.append(dep)
            elif not dep.startswith('Mathlib.') and not (
                node in ('scripts.Audit', 'scripts.DeclarationInventory') and dep == 'Lean.Elab.Command'
            ):
                raise SystemExit(f"unknown import {dep} in {node}")
    if seen != files.keys():
        raise SystemExit(f"uncovered files: {files.keys() - seen}")
    print("All first-party Lean files accounted for.")


def packages():
    manifest = json.loads((ROOT / 'lake-manifest.json').read_bytes())
    base = ROOT / manifest['packagesDir']
    for package in manifest['packages']:
        path = base / package['name']

        def git(*args):
            return subprocess.check_output(['git', '--no-optional-locks', '-C', str(path), *args],
                                           text=True).strip()

        if (not (path / '.git').is_dir() or git('rev-parse', 'HEAD') != package['rev']
                or git('status', '--porcelain=v1', '--untracked-files=all')
                or any(s[0] != 'H' for s in git('ls-files', '-v').splitlines())):
            raise SystemExit(f"package mismatch: {package['name']}")
        print(package['name'], package['rev'], 'clean')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packages', action='store_true', help='also check installed Lake dependencies')
    args = parser.parse_args()
    sources()
    if args.packages:
        packages()
