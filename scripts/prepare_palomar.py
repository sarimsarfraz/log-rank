#!/usr/bin/env python3
"""Make a separate Comparator statement or a private submission source ZIP.

No network operations. Never rewrites a proof source. The five intentional
statement stubs belong only to the export's Challenge, outside the Solution
import graph. The export includes the project's Apache-2.0 license.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parents[1]
CONFIG = json.loads((ROOT / "comparator.json").read_bytes())
SOURCE = "LogRank/PaperAudit/Equivalence.lean"


def text(name):
    return (ROOT / name).read_text(encoding="utf8")


def excerpt(name, start, end):
    s = text(name)
    i = s.index(start)
    return s[i:s.index(end, i)].rstrip()


def trusted():
    """Use verbatim types. In particular compare the proof argument of Nat.find."""
    intro = text("Challenge.lean")
    docs = {
        "def sign ": "Sign encoding, with true represented by one.",
        "def additionMatrix ": "The sign matrix of the Boolean function evaluated at the sum.",
        "def coeff ": "The normalized Fourier coefficient at the additive character s.",
        "def support ": "The set of characters with nonzero coefficient.",
        "def sparsity ": "The cardinality of the Fourier support.",
        "def RankIdentity ": "The real rank of the addition matrix equals the Fourier sparsity.",
        "abbrev Cube ": "The Boolean cube as a finite additive group.",
        "def XorSubpower ": "Every positive power of sparsity bounds the parity cost up to a constant.",
        "def AbelianSubpower ": "Uniform character-tree and two-party bounds for addition.",
        "def tangentRate ": "Stretched exponential in the natural logarithm of two plus rank.",
    }
    for key, doc in docs.items():
        assert intro.count("\n" + key) == 1
        intro = intro.replace("\n" + key, "\n/-- " + doc + " -/\n" + key)
    tree = excerpt(SOURCE, "set_option genCtorIdx", "theorem sound")
    tree = tree.replace("def height :", "/-- Maximum number of queries on a branch. -/\ndef height :")
    tree = tree.replace("def run :", "/-- Common output of the tree on a private input pair. -/\ndef run :")
    rect = excerpt("LogRank/ScaleAsymptotic/Matrices.lean", "/-- Monochromatic", "lemma of_joint")
    lit = excerpt("LogRank/TangentAudit/Equivalence.lean", "/-- Independent", "theorem literal")
    lit = lit.replace("def ZeroOne :", "/-- Optimal cost for literal zero-one entries and nonempty sides. -/\ndef ZeroOne :")
    # Lean shares the proof for the numeral two *within a module*. The two
    # original definitions live in different modules. Spell out the very
    # same Nat.AtLeastTwo instance proof and name so bodies compare literally.
    def numeral(n):
        return f"""/-- The standard instance proof for the numeral two. The original module
generates this auxiliary name automatically. Reusing the name here keeps the
literal term of the real numeral unchanged in this single-file statement. -/
theorem {n}._proof_1 : Nat.AtLeastTwo (1+1) :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)

attribute [local instance 2000] {n}._proof_1

"""
    rect = numeral("MatrixRectangle") + rect
    lit = numeral("Literal") + lit
    # These declarations are deliberately independent of the proof module.
    result = intro.rstrip() + """

/-!
# Optimal cost and literal matrices

Compare the following statements against the proved declarations in Solution.
The fifth comparison, attainability, checks the proof argument in the definition
of optimal depth. None of these statement stubs is imported by the proof.
-/
namespace LogRank.PaperAudit
open Matrix Finset Real
open scoped Classical Matrix
variable {X Y : Type}

""" + tree + """

end Tree

variable [Fintype X] [Fintype Y]

/-- Every finite Boolean function has a computing tree of finite height. -/
""" + excerpt(SOURCE, "lemma attainable", "  obtain ⟨g,hg,he⟩") + """
  sorry

/-- Minimum possible worst-case bit depth over computing trees. -/
""" + excerpt(SOURCE, "def D (", "lemma optimal") + """

/-- Read a zero-one matrix as its indicator of the value one. -/
""" + excerpt(SOURCE, "def readBit (", "omit [Fintype") + """

end LogRank.PaperAudit

namespace LogRank.ScaleAsymptotic
open Finset Matrix
open scoped Classical
variable {X Y : Type} [Fintype X] [Fintype Y]

""" + rect + """

end LogRank.ScaleAsymptotic

namespace LogRank.TangentAudit
open Matrix Finset Real PaperAudit ScaleAsymptotic
open scoped Classical

""" + lit + """

end LogRank.TangentAudit

namespace LogRank

/-- The archived conjunction. The fifth conjunct is the general rank bound. -/
""" + excerpt("Solution.lean", "theorem challenge :", "  ⟨rank_identity,") + """ by
  sorry
"""
    for name, doc in [
        ("tangent_bound", "Uniform communication and rectangle bounds over injective real encodings."),
        ("tangent_literal", "Optimal tree depth and a nonempty rectangle for two literal entries."),
        ("tangent_zero_one", "Optimal tree depth for zero-one entries on nonempty finite types."),
    ]:
        signature = excerpt("LogRank/TangentRun/Complete.lean", "theorem " + name + " :", ":=")
        result += f"\n/-- {doc} -/\n{signature} := by\n  sorry\n"
    result += "\nend LogRank\n"
    assert len(result.encode()) <= 100 * 1024 and len(result.splitlines()) <= 1000
    assert result.count("  sorry\n") == len(CONFIG["theorem_names"]) == 5
    assert not CONFIG["definition_names"]
    assert CONFIG["challenge_module"] == "Challenge" and CONFIG["solution_module"] == "Solution"
    assert all(dep.startswith("Mathlib.") for dep in re.findall(r"^public import (\S+)", result, re.M))
    return result


def export(out):
    # Use a fixed allowlist. The proof imports the identical definitions under
    # a fresh module name, so no theorem stub is reachable from Solution.
    members = {"Challenge.lean": trusted().encode(), "FrozenDefinitions.lean": text("Challenge.lean").encode()}
    rerouted = []
    for file in [ROOT / "Solution.lean", ROOT / "SpecAudit.lean", *sorted((ROOT / "LogRank").rglob("*.lean")),
                 *sorted((ROOT / "SpecAudit").rglob("*.lean"))]:
        assert file.is_file() and not file.is_symlink()
        relative = file.relative_to(ROOT).as_posix()
        s = text(relative)
        changed = re.sub(r"(?m)^public import Challenge$", "public import FrozenDefinitions", s)
        if s != changed:
            rerouted.append(relative)
        assert not re.search(r"(?m)^.*\bimport\s+(?:all\s+)?Challenge\b", changed)
        members[relative] = changed.encode()
    assert len(rerouted) == 13
    for name in ("formalization.yaml", "LICENSE", "comparator.json", "lean-toolchain", "lake-manifest.json",
                 "paper/tangent-log-rank.pdf", ".gitignore"):
        members[name] = (ROOT / name).read_bytes()
    lake = text("lakefile.toml").replace('defaultTargets = ["Solution", "SpecAudit"]',
                                        'defaultTargets = ["Solution", "SpecAudit", "Challenge"]')
    members["lakefile.toml"] = (lake + '\n[[lean_lib]]\nname = "FrozenDefinitions"\n').encode()
    members["README.md"] = ("""# Breaking the Polynomial Barrier for the Log-Rank Conjecture

""" + text("docs/COMPARISON.md").strip() + """

## Reproduction

This is a separate statement layout. The trusted Challenge contains five
intentional theorem stubs. The proof imports FrozenDefinitions, which is
the original statement vocabulary. The proof does not import Challenge.
The following source files have only their definition import redirected.

""" + "".join(f"- {p}\n" for p in rerouted) + """
Build with the pinned toolchain using lake build and replay the proof with
LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v Solution.
Run the stock Linux CLI with lake comparator --config=comparator.json.
Check distribution authorization and applicable registry rules separately.
The license is in LICENSE. A local comparison is not a registry determination.
""").encode()
    with ZipFile(out, "x") as archive:
        for name, data in sorted(members.items()):
            item = ZipInfo(name, (2026, 12, 14, 0, 0, 0))
            item.create_system = 3
            item.external_attr = 0o100644 << 16
            archive.writestr(item, data, compress_type=ZIP_DEFLATED, compresslevel=7)
    with ZipFile(out) as archive:
        assert archive.testzip() is None and set(archive.namelist()) == members.keys()
    print(len(members), "archive members,", len(rerouted), "imports redirected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new file outside the verified repository")
    parser.add_argument("--statement", action="store_true", help="generate only the standalone trusted source")
    args = parser.parse_args()
    target = args.output.resolve()
    if ROOT == target or ROOT in target.parents:
        parser.error("the export must be separate from the verified tree")
    if args.statement:
        with target.open("xb") as out:
            out.write(trusted().encode())
    else:
        export(target)
    print(sha256(target.read_bytes()).hexdigest(), target.name)
