#!/usr/bin/env python3
"""Resolve the paper index in Lean and check its defining modules and axioms.

Run after lake build. No generated file enters the proof graph. Only the
literal mathematical comparison and published prose require a human reading.
"""
import argparse
import csv
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
HEADLINES = {
    "LogRank." + n for n in (
        "tangent_bound", "tangent_literal", "tangent_zero_one", "challenge",
        "tangent_groups", "tangent_products", "TangentAudit.Transcripts.direct",
        "tangent_finite_outputs",
    )
} | {"textbook_stretched_exp_log_rank", "textbook_coloring"}
EXACT = {"ExactCommunication." + n for n in ("one_bit_input", "rank_bound", "at_zero", "deterministic")}
ROW = re.compile(r"\\maprow\{([^{}]+)\}\{([^{}]+)\}\{([^{}]+)\}")
NAME = re.compile(r"^[\w'.]+$")
LABEL = re.compile(r"\\begin\{(?:theorem|lemma|prop|cor|definition)\}(?:\[[^\]]+\])?\\label\{([^}]+)\}")


def index(paper):
    table = (paper / "tangent/map.tex").read_text(encoding="utf8")
    # Read the included files in typesetting order. A subsection can live in
    # its own file while still belonging to the previous numbered section.
    anchors = {}
    labels = set()
    included = set()
    def contents(path):
        assert path not in included, path
        included.add(path)
        return re.sub(r"\\input\{(tangent/\w+)\}",
                      lambda m: contents(paper / (m[1] + ".tex")), path.read_text(encoding="utf8"))
    text = contents(paper / "main.tex")
    assert included == set((paper / "tangent").glob("*.tex")) | {paper / "main.tex"}
    labels.update(LABEL.findall(text))
    owner = None
    for token in re.finditer(r"\\section\{[^\n]*?\}\\label\{(sec:[^{}]+)\}|\\label\{([^}]+)\}", text):
        if token[1]:
            owner = token[1]
        anchor = token[1] or token[2]
        assert owner and anchor not in anchors, anchor
        anchors[anchor] = owner
    printed = {}
    printed_pairs = set()
    for section, filename, decl in ROW.findall(table):
        assert anchors.get(section) == section, section
        if filename.split("/")[0] not in {"Challenge", "Solution", "SpecAudit", "scripts"}:
            filename, decl = "LogRank/" + filename, "LogRank." + decl
        assert decl not in printed, decl
        printed[decl] = filename.replace("/", ".")
        printed_pairs.add((section, decl))
    assert len(printed) == len(printed_pairs) == table.count(r"\maprow{")
    expected = {}
    covered = set()
    indexed_pairs = set()
    rows = set()
    with (ROOT / "docs/lean-map.tsv").open(encoding="utf8", newline="") as file:
        for row in csv.DictReader(file, delimiter="\t"):
            m, d = row["module"], row["declaration"]
            assert NAME.fullmatch(d) and NAME.fullmatch(m), (m, d)
            assert all(x for x in m.split(".")) and all(x for x in d.split("."))
            src = ROOT.joinpath(*m.split(".")).with_suffix(".lean")
            assert src.is_file() and not src.is_symlink(), src
            assert row["anchor"] in anchors, row
            key = (row["anchor"], m, d)
            assert key not in rows, key
            rows.add(key)
            indexed_pairs.add((anchors[row["anchor"]], d))
            if row["anchor"] == "cor:quantum":
                assert m == "scripts.ExactCommunication", row
            covered.add(row["anchor"])
            assert expected.setdefault(d, m) == m, (m, d)
    assert labels <= covered, labels - covered
    assert anchors.keys() == covered, anchors.keys() ^ covered
    assert printed_pairs <= indexed_pairs, printed_pairs - indexed_pairs
    assert HEADLINES <= expected.keys(), HEADLINES - expected.keys()
    assert EXACT <= expected.keys(), EXACT - expected.keys()
    assert printed.items() <= expected.items(), printed.items() - expected.items()
    print(f"{len(printed)} printed entries, {len(anchors)} labels, {len(labels)} numbered statements "
          f"and {len(expected)} distinct indexed declarations.", flush=True)
    return expected


def program(expected):
    out = [
        "import Solution", "import SpecAudit", "import SpecAudit.FiniteOutputs", "import scripts.ExactCommunication",
        "import Lean.Elab.Command", "open Lean",
        "set_option maxHeartbeats 0 in", "run_cmd do",
        "  let env ← getEnv",
        "  let mut sources : NameMap Name := {}",
        "  for m in env.header.moduleNames, data in env.header.moduleData do",
        "    if m == `Solution || m == `Challenge || m == `scripts.ExactCommunication ||",
        "        (`SpecAudit).isPrefixOf m || (`LogRank).isPrefixOf m then",
        "      for c in data.constNames do sources := sources.insert c m",
        "  let entries : List (String × String) := [",
        ",\n".join("    (" + json.dumps(d, ensure_ascii=False) + ", " + json.dumps(m) + ")"
                    for d, m in sorted(expected.items())), "  ]",
        "  for (d, m) in entries do",
        "    let some here := sources.find? d.toName | throwError \"Declaration absent: {d}\"",
        "    unless here == m.toName do throwError \"Expected {m} for {d}, found {here}\"",
        "  logInfo m!\"Resolved all {entries.length} declarations in their defining modules.\"",
        "set_option pp.funBinderTypes true",
        "set_option pp.piBinderTypes true",
        "set_option pp.proofs true",
    ]
    for name in sorted(expected):
        # Check the declaration by name. Elaborating it as an application with
        # @ can exceed the printer's recursion limit on a deep proof term.
        out += [f"#check {name}", f"#print axioms {name}"]
    return "\n".join(out) + "\n"


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--paper", type=Path, default=ROOT / "paper")
    cli.add_argument("--index-only", action="store_true")
    cli.add_argument("--replay-exact", action="store_true",
                     help="also replay the supplementary proof in a fresh kernel")
    args = cli.parse_args()
    expected = index(args.paper)
    if args.index_only:
        return
    # The additional check is independent of the frozen project. Compile it
    # from source outside the checkout and expose it only to this audit.
    with TemporaryDirectory(dir=ROOT.parent, prefix="exact-communication-") as tmp:
        target = Path(tmp) / "scripts/ExactCommunication.olean"
        target.parent.mkdir()
        built = subprocess.run(["lake", "env", "lean", "-o", str(target),
                                "scripts/ExactCommunication.lean"], cwd=ROOT, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if built.returncode or "warning:" in built.stdout:
            raise SystemExit(built.stdout)
        for d in EXACT:
            assert f"'{d}' depends on axioms: [propext, Classical.choice, Quot.sound]" in built.stdout
        env = dict(os.environ, LEAN_PATH=tmp, LEAN_NUM_THREADS="1")
        if args.replay_exact:
            subprocess.run(["lake", "env", "leanchecker", "--fresh", "-v",
                            "scripts.ExactCommunication"], cwd=ROOT, env=env, check=True)
        process = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, env=env,
                                 input=program(expected), text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(process.stdout, end="")
    process.check_returncode()
    if re.search(r"failed to pretty print|error pretty printing|warning:|error:|⋯", process.stdout, re.I):
        raise SystemExit("Lean reported a diagnostic in the paper index")
    # Check the names in the type displays as well as in the axiom reports.
    # Universe-polymorphic declarations can print a suffix such as .{u, v}.
    rendered = re.findall(r"^@?(\w[\w'.]*?)(?=\.{|\s|:)", process.stdout, re.M)
    displayed = [d for d in rendered if d in expected]
    assert displayed == sorted(expected), set(expected) - set(displayed)
    reports = {d: set(ax.split(", ")) for d, ax in re.findall(
        r"'([^']+)' depends on axioms: \[([^]]+)\]", process.stdout)}
    for d in re.findall(r"'([^']+)' does not depend on any axioms", process.stdout):
        reports[d] = set()
    assert reports.keys() == expected.keys(), reports.keys() ^ expected.keys()
    for d, ax in reports.items():
        assert ax <= ALLOWED and (d not in HEADLINES | EXACT or ax == ALLOWED), (d, ax)
    print(f"All {len(reports)} axiom reports passed, including {len(HEADLINES)} library roots "
          f"and {len(EXACT)} supplementary protocol checks.")


if __name__ == "__main__":
    main()
