# Reproducing the log-rank proof

Use a fresh extraction or clone at an identified commit. Work in the directory containing `lean-toolchain`. You need Git, Python 3.10+, Bash and elan. Initial provisioning obtains the pinned packages and Mathlib cache. The source scan and checksum tests themselves are local. A complete rebuild and the fresh replays take substantial time and disk space.

### 1. Inspect the statement and source

Start with [the textbook tree and theorem](../SpecAudit.lean), then compare [the protocol, rank and quantifiers](../Challenge.lean#L48) with [the explicit transcript formulation](../LogRank/TangentAudit/Transcript.lean#L198). The plan and rectangles precede the law in the last formulation.

```sh
# macOS
shasum -a 256 -c SHA256SUMS
# On Linux use sha256sum --check --quiet SHA256SUMS instead.
python3 scripts/check_sources.py
```

Check the archive digest against an independently obtained release digest too. An internal manifest cannot authenticate its own origin.

### 2. Build, print and replay

Run from a fresh source tree. Skip the cache command only if dependencies are already provisioned. Verify the Lean commit and Mathlib pin shown in the main README.

```bash
set -euo pipefail
lean --version
source scripts/env.sh
python3 scripts/verify.py --cache
python3 scripts/check_sources.py --packages
lake build Solution SpecAudit SpecAudit.FiniteOutputs
python3 scripts/verify.py
lake env lean SpecAudit.lean
lake env lean scripts/PrintStatements.lean
lake env lean scripts/ProtocolEquivalence.lean
lake env lean scripts/DeclarationInventory.lean
python3 scripts/check_paper.py --replay-exact
for root in Solution SpecAudit SpecAudit.FiniteOutputs; do
  LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v "$root"
done
lake env bash scripts/second-kernel.sh
```

`verify.py` builds and checks the frozen graph and replays `Solution`. The explicit loop repeats that replay and covers both audit roots. The paper check resolves the index, verifies defining modules and axioms, and compiles the finite coherent exact-communication argument outside the graph. Check the printed types and the axioms `propext`, `Classical.choice` and `Quot.sound`. See [the verification notes](VERIFICATION.md) for generated helpers and the scope of the source audit.

The [additional proof checker](../scripts/second-kernel.sh) exports the five comparison targets plus the fixed-partition theorem from the built canonical `Solution`. It checks the theorem names and axiom list, then runs `con-ron --verified` locally. Its output concerns that export and the pinned toolchain. Readers must still decide whether the definitions express the intended mathematics. The checker does not certify priority, prose or authorship.

### 3. Compare against the stand-alone statement

The two layouts have different roots. The canonical `Challenge.lean` contains the original definitions. The generated layout puts five theorem placeholders only in its trusted statement and redirects the solution's definition imports. The proof side never imports a placeholder.

On a supported Linux host with the stock Comparator prerequisites, use a new directory. The [manual workflow](../.github/workflows/verify.yml) gives the runner environment and targeted Mathlib cache steps.

```bash
set -euo pipefail
base="$PWD"
dir="$(mktemp -d)"
python3 scripts/prepare_palomar.py "$dir/compare.zip"
python3 -m zipfile -e "$dir/compare.zip" "$dir/project"
cd "$dir/project"
source "$base/scripts/env.sh"
cmp FrozenDefinitions.lean "$base/Challenge.lean"
lake build Challenge Solution SpecAudit SpecAudit.FiniteOutputs
LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v Solution
lake comparator --config=comparator.json 2>&1 | tee "$dir/comparison.log"
grep -F 'Lean default kernel accepts the solution' "$dir/comparison.log"
grep -F 'Your solution is okay!' "$dir/comparison.log"
```

Linux namespace support and bubblewrap are needed for stock sandboxed comparison. A Mac can run `python3 scripts/check_comparison.py` back in the built canonical root as a diagnostic. Local success does not confer registry acceptance. The [scope account](COMPARISON.md) explains all five statements.
