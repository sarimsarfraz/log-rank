#!/usr/bin/env bash
# Run the full portable proof checks. See docs/REPRODUCE.md for the separate
# sandboxed Linux Comparator and for the individual commands.
set -euo pipefail
if [[ $# -gt 0 ]]; then
  echo "Usage: bash verify.sh"
  echo "Checks the complete Lean proof. Downloads the pinned tools and dependencies as needed."
  [[ $# == 1 && ( $1 == --help || $1 == -h ) ]] && exit 0
  exit 2
fi
unset CDPATH
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE PYTHONPATH LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT ELAN_TOOLCHAIN
export PYTHONDONTWRITEBYTECODE=1
for cmd in git python3 curl tar; do
  command -v "$cmd" >/dev/null || { echo "Please install $cmd and try again." >&2; exit 1; }
done
python3 -c 'import sys; sys.exit(0 if sys.version_info >= (3,10) and __debug__ else "Use Python 3.10+ with assertions enabled.")'

mkdir -p .lake
log="$PWD/.lake/verification.log"
: > "$log"
stage="Starting"
on_exit() {
  local result=$?
  if [[ "$result" != 0 ]]; then
    printf '\nVerification stopped during "%s". Last log lines follow.\n' "$stage" >&2
    tail -n 18 "$log" >&2
    printf 'Full log: %s\n' "$log" >&2
  fi
}
trap on_exit EXIT
step() {
  stage=$1
  printf '\n%s\n' "$stage" | tee -a "$log"
}
# Keep verbose Lean output available without printing thousands of declarations.
run() {
  printf ' + %s\n' "$*" | tee -a "$log"
  "$@" 2>&1 | tee -a "$log" | awk '
    / Built / { if (++built % 250 == 0) { print "   " built " build steps completed"; fflush() } }
    /^(All first-party Lean files|[0-9]+ project modules|Lean \(version|Checked [0-9]+ local|Axiom union|Build completed successfully|replaying |All [0-9]+ axiom reports passed|Lake.Check\.|con-ron: accepted|Export SHA-256|Axioms \[|Second proof checker passed)/ { print; fflush() }'
}
snapshot() {
  python3 - <<'PY'
from pathlib import Path
from hashlib import sha256
import sys
sys.path.insert(0, "scripts")
from release import manifest
entries = manifest()
if not {"lean-toolchain", "lake-manifest.json", "lakefile.toml", "verify.sh",
        "docs/V39_PROOF.sha256", "SpecAudit.lean", "SpecAudit/FiniteOutputs.lean"} <= entries.keys():
    raise SystemExit("Incomplete source manifest")
frozen = Path("docs/V39_PROOF.sha256").read_text().splitlines()
if len(set(frozen)) != 3222:
    raise SystemExit("Incomplete list of proof modules")
for row in frozen:
    digest, name = row.split("  ", 1)
    if entries.get(name) != digest:
        raise SystemExit("Wrong proof source: " + name)
print(sha256(Path("SHA256SUMS").read_bytes()).hexdigest())
PY
}
identity() {
  if [[ -e .git ]]; then
    git diff --quiet HEAD -- || { echo 'Use a clean checkout to verify a named commit.' >&2; return 1; }
    git rev-parse HEAD
  else
    echo "source archive"
  fi
}

step "1/8  Checking the source files"
before=$(snapshot)
revision=$(identity)
echo "Verifying $revision" | tee -a "$log"
echo "Manifest SHA-256 $before" | tee -a "$log"
echo "Detailed log: $log"
run python3 scripts/check_sources.py
source scripts/env.sh

step "2/8  Locating Lean 4.36.0"
pin=$(cat lean-toolchain)
[[ "$pin" == leanprover/lean4:v4.36.0 ]]
compiler=611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
tools=toolchains/leanprover--lean4---v4.36.0/bin
bin="${ELAN_HOME:-$HOME/.elan}/$tools"
if [[ ! -x "$bin/lean" ]]; then
  # Only install into this checkout. Verify the installer before unpacking it.
  export ELAN_HOME="$PWD/.lake/elan"
  bin="$ELAN_HOME/$tools"
  if [[ ! -x "$ELAN_HOME/bin/elan" ]]; then
    case "$(uname -s)-$(uname -m)" in
      Linux-x86_64)   arch=x86_64-unknown-linux-gnu;   sha=797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4 ;;
      Linux-aarch64)  arch=aarch64-unknown-linux-gnu;  sha=bcbd317af7c5b6a14c55cbaa601045f4bd2513ec36ae38cc0764bd894e270695 ;;
      Darwin-x86_64)  arch=x86_64-apple-darwin;        sha=bc2d0b6e303237480fe03080469f758748775a3f84d84c979e6ecce0517f425e ;;
      Darwin-arm64)   arch=aarch64-apple-darwin;       sha=168e74a381e01c4d6d322f04dc72ab08fec416cbfb3aaa7805f209231f61acf6 ;;
      *) echo "Use macOS or Linux on x86-64 or ARM64." >&2; exit 1 ;;
    esac
    setup=$(mktemp -d "$TMPDIR/installer.XXXXXXXX")
    run curl -fsSL --proto '=https' --proto-redir '=https' --retry 3 \
      "https://github.com/leanprover/elan/releases/download/v4.5.0/elan-$arch.tar.gz" -o "$setup/elan.tar.gz"
    python3 - "$setup/elan.tar.gz" "$sha" <<'PY'
import hashlib, pathlib, sys
if hashlib.sha256(pathlib.Path(sys.argv[1]).read_bytes()).hexdigest() != sys.argv[2]:
    raise SystemExit("Elan download failed the SHA-256 check.")
PY
    tar -xzf "$setup/elan.tar.gz" -C "$setup" elan-init
    run "$setup/elan-init" -y --no-modify-path --default-toolchain none
  fi
  if [[ ! -x "$bin/lean" ]]; then
    run "$ELAN_HOME/bin/elan" toolchain install "$pin"
  fi
fi
export PATH="$bin:$PATH"
for cmd in lean lake leanchecker leanexport con-ron; do
  [[ -x "$bin/$cmd" ]] || { echo "Missing $cmd in $bin" >&2; exit 1; }
done
lean --version | tee -a "$log" | grep -F "$compiler"

step "3/8  Fetching and checking the pinned dependencies"
run python3 scripts/verify.py --cache
run python3 scripts/check_sources.py --packages
fetched=$(snapshot)
[[ "$fetched" == "$before" ]] || { echo "Sources changed during dependency setup." >&2; exit 1; }

step "4/8  Building the proof and replaying Solution in a fresh kernel"
run lake build Solution SpecAudit SpecAudit.FiniteOutputs
run python3 scripts/verify.py

step "5/8  Checking the theorem statements and all compiled declarations"
export LEAN_NUM_THREADS=1
run lake env lean SpecAudit.lean
run lake env lean scripts/PrintStatements.lean
run lake env lean scripts/ProtocolEquivalence.lean
run lake env lean scripts/DeclarationInventory.lean
run python3 scripts/check_comparison.py

step "6/8  Checking the paper index and replaying the supplementary proofs"
run python3 scripts/check_paper.py --replay-exact
for root in SpecAudit SpecAudit.FiniteOutputs; do
  run lake env leanchecker --fresh -v "$root"
done

step "7/8  Checking the six main results with a second kernel"
run lake env bash scripts/second-kernel.sh

step "8/8  Rechecking the sources and dependencies"
run python3 scripts/check_sources.py --packages
after=$(snapshot)
current=$(identity)
[[ "$before" == "$after" && "$revision" == "$current" ]] || {
  echo "Sources changed during verification." >&2; exit 1;
}
printf '\nAll Lean checks passed. Verified %s\nManifest SHA-256 %s\n' "$revision" "$before" | tee -a "$log"
