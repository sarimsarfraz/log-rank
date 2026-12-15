#!/usr/bin/env bash
# From the repository root after lake build, run lake env bash scripts/second-kernel.sh
# Each export is local. No source or proof term is uploaded.
set -euo pipefail
test -f comparator.json
test -f LogRank/TangentAudit/Transcript.lean
for exe in lean leanexport con-ron python3; do command -v "$exe" >/dev/null; done
lean --version | grep -F 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
work="$(mktemp -d "${TMPDIR:-/tmp}/logrank-export.XXXXXXXX")"
trap 'rm -f -- "$work/roots.txt" "$work/proofs.ndjson"; rmdir -- "$work"' EXIT
python3 - <<'PY' > "$work/roots.txt"
import json
from pathlib import Path
cfg=json.loads(Path("comparator.json").read_text())
targets=cfg["theorem_names"]
assert len(targets)==5 and "LogRank.tangent_bound" in targets
assert set(cfg["permitted_axioms"])=={"propext","Quot.sound","Classical.choice"}
for t in [*targets,"LogRank.TangentAudit.Transcripts.direct"]:
    print(t)
PY
roots=()
while IFS= read -r line; do roots+=("$line"); done < "$work/roots.txt"
printf 'Checking %s\n' "${roots[@]}"
export LEAN_NUM_THREADS=1
leanexport Solution -- Quot Quot.mk Quot.lift Quot.ind "${roots[@]}" propext Classical.choice Quot.sound \
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor \
  Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char \
  optParam autoParam semiOutParam outParam > "$work/proofs.ndjson"
python3 - "$work" <<'PY'
# Inventory for the pinned lean4export format. con-ron checks the proofs separately.
import hashlib, json, sys
from pathlib import Path
base=Path(sys.argv[1])
expected=set((base/'roots.txt').read_text().splitlines())
found=set()
axioms=set()
names={0:''}
sha=hashlib.sha256()
with (base/'proofs.ndjson').open('rb') as stream:
    for line in stream:
        sha.update(line)
        if not line.startswith((b'{"in":', b'{"axiom":', b'{"thm":')): continue
        row=json.loads(line)
        if 'in' in row:
            tag=row.get('str') or row['num']
            pre=names[tag['pre']]
            names[row['in']]=(pre+'.' if pre else '')+str(tag.get('str',tag.get('i')))
        elif 'axiom' in row: axioms.add(names[row['axiom']['name']])
        elif 'thm' in row:
            name=names[row['thm']['name']]
            if name in expected: found.add(name)
print('Export SHA-256',sha.hexdigest())
print('Found theorems',sorted(found))
print('Axioms',sorted(axioms))
if expected!=found or axioms!={'propext','Classical.choice','Quot.sound'}:
    raise SystemExit('Unexpected theorem or axiom inventory')
PY
con-ron --verified --jobs=2 --progress=10000 "$work/proofs.ndjson"
echo "Second proof checker passed."
