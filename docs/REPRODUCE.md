# Reproducing the log-rank proof

## One command

From a clean checkout or an extracted source archive, run

```bash
bash verify.sh
```

You need macOS or Linux (x86-64 or ARM64), Bash, Git, Python 3.10+, curl, tar and internet access. Allow about 25 GB of free disk space and several hours. Start in the directory containing `lean-toolchain`. The script uses the pinned Lean installation if available. Otherwise it verifies the elan installer against a pinned SHA-256 digest and installs Lean under `.lake/elan` without changing your shell profile or default toolchain.

The command checks the source hashes, fetches the pinned dependencies, builds the proof and runs the checks in sections 1 and 2 below. It also compares the five advertised statements locally. It stops on failure and saves output in `.lake/verification.log`. A successful run ends with `All Lean checks passed.`, the Git commit (or `source archive`) and the SHA-256 digest of `SHA256SUMS`. Check the commit or archive digest against a trusted copy.

The [Linux workflow](../.github/workflows/verify.yml) runs the same command. A separate job runs the sandboxed Comparator in section 3. Neither check requires submitting anything to a registry.

## Running the checks individually

The commands below assume you have already installed the pinned Lean toolchain with elan.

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
export LEAN_NUM_THREADS=1
lake env lean SpecAudit.lean
lake env lean scripts/PrintStatements.lean
lake env lean scripts/ProtocolEquivalence.lean
lake env lean scripts/DeclarationInventory.lean
python3 scripts/check_comparison.py
python3 scripts/check_paper.py --replay-exact
for root in SpecAudit SpecAudit.FiniteOutputs; do
  LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v "$root"
done
lake env bash scripts/second-kernel.sh
```

`verify.py` builds and checks the frozen graph and replays `Solution`. The loop replays both audit roots. The paper check resolves the index, verifies defining modules and axioms, and compiles the finite coherent exact-communication argument outside the graph. Check the printed types and the axioms `propext`, `Classical.choice` and `Quot.sound`. See [the verification notes](VERIFICATION.md) for generated helpers and the scope of the source audit.

The [additional proof checker](../scripts/second-kernel.sh) exports the five comparison targets plus the fixed-partition theorem from the built canonical `Solution`. It checks the theorem names and axiom list, then runs `con-ron --verified` locally. Its output concerns that export and the pinned toolchain. Readers must still decide whether the definitions express the intended mathematics. The checker does not certify priority, prose or authorship.

The local comparison creates a temporary `Advertised.lean` with five statement placeholders. The `sorry` warnings for that file are expected. The proof never imports this file. The comparison checks the five theorem types and their axioms against the compiled solution.

### 3. Separate Linux check against the stand-alone statement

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

Linux namespace support and bubblewrap are needed for stock sandboxed comparison. Local success does not confer registry acceptance. The [scope account](COMPARISON.md) explains all five statements.
