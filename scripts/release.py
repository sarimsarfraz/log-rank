#!/usr/bin/env python3
"""Build a deterministic source ZIP from the verified manifest.

Run from a verified checkout. The output must be a new file outside the
repository. No files are fetched or published.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from verify import CONFIG, ROOT, digest, graph, require

MANIFEST = Path("SHA256SUMS")
DATE = (2026, 12, 14, 0, 0, 0)
PDF = "paper/tangent-log-rank.pdf"
DOCS = {".md", ".tex", ".tsv", ".sha256"}
EXTRA = {".github/workflows/verify.yml", ".gitignore", "CITATION.cff", "LICENSE",
         "comparator.json", "formalization.yaml", "scripts/second-kernel.sh", "verification.json",
         "verify.sh", "scripts/env.sh", "scripts/check_sources.py", "scripts/check_paper.py",
         "scripts/check_comparison.py", "scripts/prepare_palomar.py", "scripts/release.py",
         "scripts/DeclarationInventory.lean", "scripts/PrintStatements.lean", "scripts/ExactCommunication.lean",
         "scripts/ProtocolEquivalence.lean", "docs/expanded-statements.txt",
         "SpecAudit.lean", "SpecAudit/FiniteOutputs.lean", PDF}


def manifest():
    checked = {}
    for line in MANIFEST.read_text(encoding="utf8").splitlines():
        match = re.fullmatch(r"([a-f0-9]{64})  ([A-Za-z0-9._/-]+)", line)
        require(match is not None, f"Malformed manifest line: {line[:80]}")
        expected, name = match.groups()
        parts = PurePosixPath(name).parts
        require(parts and name == "/".join(parts) and not name.startswith("/") and
                not {"..", ".lake", ".git"}.intersection(parts), "Invalid member path")
        p = Path(name)
        require(name not in checked and p != MANIFEST, f"Duplicate or recursive member: {name}")
        require(p.is_file() and all(not q.is_symlink() for q in (p, *p.parents)),
                f"Missing file or link: {p}")
        require(p.stat().st_size < 2 * 1024**2, f"Unexpected file size: {p}")
        require(sha256(p.read_bytes()).hexdigest() == expected, f"Stale manifest entry: {p}")
        checked[name] = expected
    return checked


def main():
    require(Path.cwd() == ROOT, "Run from the repository root")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="New ZIP outside the repository")
    dest = parser.parse_args().archive.resolve()
    require(ROOT not in dest.parents and dest != ROOT, "Keep the archive outside the repository")
    require(not dest.exists() and dest.suffix == ".zip", "Choose a new ZIP filename")
    require(MANIFEST.is_file() and not MANIFEST.is_symlink(), "Missing regular file SHA256SUMS")
    expected = manifest()
    files, _ = graph()
    verify_inputs = files + [Path(p) for p in (*CONFIG, "scripts/Audit.lean", "scripts/verify.py")]
    inputs = digest(verify_inputs)
    for receipt in (Path(".lake/verified.json"), Path("verification.json")):
        evidence = json.loads(receipt.read_bytes())
        require(evidence["exit"] == 0 and evidence["files"] == inputs and
                "replaying Solution with --fresh" in evidence["replay"],
                f"Verification does not match the current proof files: {receipt}")
    required = set(inputs) | EXTRA | {"README.md", "docs/V39_PROOF.sha256", "docs/lean-map.tsv",
                                      "docs/VERIFICATION.md", "docs/PALOMAR.md", "paper/main.tex"}
    require(required <= expected.keys(), f"Missing release files: {required - expected.keys()}")
    for name in expected.keys() - required:
        require(Path(name).suffix in DOCS, f"Unexpected release file: {name}")
    expected[MANIFEST.name] = sha256(MANIFEST.read_bytes()).hexdigest()
    if Path(".git").exists():
        tracked = subprocess.check_output(["git", "ls-files", "-z"]).decode().split("\0")
        require(set(tracked[:-1]) == expected.keys(), "Manifest differs from the Git file list")
        for cmd in (["git", "diff", "--quiet"], ["git", "diff", "--cached", "--quiet"]):
            require(subprocess.call(cmd) == 0, "Commit the checked files before packaging")
    with ZipFile(dest, "x") as z:
        for name in sorted(expected):
            data = Path(name).read_bytes()
            require(sha256(data).hexdigest() == expected[name], f"Changed during packaging: {name}")
            item = ZipInfo(name, DATE)
            item.create_system = 3
            item.external_attr = 0o100644 << 16
            z.writestr(item, data, compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(dest) as z:
        require(z.testzip() is None and z.namelist() == sorted(expected), "Member check failed")
        require(all(sha256(z.read(n)).hexdigest() == h for n, h in expected.items()),
                "Archived bytes differ from the manifest")
    print(len(expected), "verified ZIP entries")
    print(sha256(dest.read_bytes()).hexdigest(), dest.name)


if __name__ == "__main__":
    main()
