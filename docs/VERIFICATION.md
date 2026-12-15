# Verification record for Release 1

The receipts below belong to the frozen proof and its original audit runs. When verifying a new distribution, use its own manifest and rerun the [reproduction sequence](REPRODUCE.md) on the exact commit. The local second-kernel script covers the five comparison declarations plus the fixed-partition theorem.

The baseline checks ran locally on 14 December 2026 UTC with the stock arm64 macOS Lean toolchain. [checks.tsv](checks.tsv) records start and end times, thread counts, exit codes and SHA-256 digests of combined command output. Timings are measurements on a prepared checkout with compiled dependencies. A new checkout may take considerably longer.

## What is preserved

All 3,222 project sources in the transitive closure of `Solution`, including `Challenge.lean` and `Solution.lean`, are byte-identical to those in the supplied v39 archive. The original toolchain file, Lake manifest and [verifier](../scripts/verify.py) are also unchanged. The [proof-only manifest](V39_PROOF.sha256) is sorted by relative filename. To check it from the root on macOS, run `shasum -a 256 -c docs/V39_PROOF.sha256`.

The new parts are [the textbook specification and coloring proof](../SpecAudit.lean), [the finite-output corollary](../SpecAudit/FiniteOutputs.lean), their Lake target, additional audit checks, the article and the distribution materials. The default build includes both specification files. Neither is imported by the frozen proof.

## Strict textbook specification

The revision dated 15 December 2026 UTC disables `autoImplicit` and `relaxedAutoImplicit` before the first declaration in [SpecAudit.lean](../SpecAudit.lean#L8). Its tree, evaluator, depth, statements and proof bodies are unchanged. The [source audit](../scripts/check_sources.py) enforces both settings. The direct Lean check and the three-target build passed. The textbook and coloring theorems each report `[propext, Classical.choice, Quot.sound]`. The quick verifier and fresh kernel replay of `SpecAudit` passed. The output for all 727 article-index entries, the expanded statements, the protocol equivalence and the declaration inventory each matched its baseline byte for byte. The 15 December rows in [checks.tsv](checks.tsv) record these targeted checks. The thread field is empty for the Python-only source scan. The [manual Linux workflow](../.github/workflows/verify.yml) runs the full checks on a new checkout and separately tests the statement export with stock Comparator.

## Baseline executions

All rows used `LEAN_NUM_THREADS=1`, including the explicit fresh replay commands.

| Command | Seconds | Exit |
| --- | ---: | ---: |
| `lake build SpecAudit` | 19.612 | 0 |
| `lake env lean scripts/Audit.lean` | 18.170 | 0 |
| `lake build` | 9.013 | 0 |
| `python3 scripts/verify.py` | 742.106 | 0 |
| `lake env leanchecker --fresh -v SpecAudit` | 440.896 | 0 |
| `lake env leanchecker --fresh -v SpecAudit.FiniteOutputs` | 387.945 | 0 |
| `lake build Solution` | 11.770 | 0 |
| `lake env leanchecker --fresh -v Solution` | 582.344 | 0 |
| `lake env lean scripts/PrintStatements.lean` | 10.666 | 0 |
| `lake env lean scripts/DeclarationInventory.lean` | 171.302 | 0 |
| `lake env lean scripts/ProtocolEquivalence.lean` | 3.639 | 0 |
| `lake build Solution SpecAudit SpecAudit.FiniteOutputs` | 13.898 | 0 |
| `python3 scripts/check_sources.py --packages` | 1.668 | 0 |
| `python3 scripts/check_paper.py --replay-exact` | 475.122 | 0 |

The [machine receipt](../verification.json) is the successful verifier output. It hashes the 3,222 frozen modules, three Lake configuration inputs, audit harness and verifier. The [full manifest](../SHA256SUMS) also hashes the two additional Lean modules, the paper and the audit documentation. The fresh checker starts from an empty environment and replays compiled declarations, including imports. It does not launch a second implementation of the kernel. The default build reused the prepared APFS cache. No dependency package was reset or cleaned.

## How the checks differ

- **Source inventory.** [check_sources.py](../scripts/check_sources.py) walks every project Lean file outside `.git` and `.lake`, including the five check scripts. It checks module headers, physical lengths, symlinks and reachability. It removes nested comments and recognized axiom-print commands before testing for forbidden tokens. The 3,229-file scan found zero active occurrences of `sorry`, `admit`, `sorryAx`, `axiom`, `axioms`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `partial`, `opaque`, `csimp`, `ofReduceBool` or `ofReduceNat`. Searching prose alone also finds ordinary words such as “partial” and “admit”.
- **Compiled declarations.** [Audit.lean](../scripts/Audit.lean) imports the complete private environment, attributes each declaration by its defining module and rejects local axioms and unsafe constants. The frozen graph has 41,480 declarations, of which 31,466 are theorems including generated ones. The two new modules add 57 declarations, including 30 theorems. Traversing their combined dependencies visited 121,689 distinct constants. The union of axioms was `[propext, Classical.choice, Quot.sound]`.
- **Axiom reports.** The verifier captured 1,824 distinct `Solution.lean` reports. The complementary [axiom table](axioms.tsv) covers all 727 declarations in the [paper index](lean-map.tsv). Of these, 722 use the three standard axioms and five use none. All ten headline statements report exactly the three allowed axioms. [check_paper.py](../scripts/check_paper.py) runs `#check` and `#print axioms` in Lean and checks each name against the module that defines it. The written comparison covers 193 labelled locations. Every labelled location has supporting index entries.
- **Meaning.** The [paper comparison](PAPER_TO_LEAN.md) records the matching hypotheses, conventions and specializations. All 27 numbered statements have supporting entries in the Lean index. A separate matrix proof verifies Corollary 24.2 for finite coherent protocols. A checked dependency and axiom list cannot establish the meaning of a prose translation, historical attribution or novelty.

## Independent statement and term checks

[PrintStatements.lean](../scripts/PrintStatements.lean) prints the [definitions and theorem types](expanded-statements.txt), including the actual `Matrix.rank`, the existential quantifiers, the private-input branches and the proof argument of `Nat.find`. [ProtocolEquivalence.lean](../scripts/ProtocolEquivalence.lean) constructs mutually inverse translations between the supplied reference tree and `TextbookProtocol`. It proves equality of depth and of the answer on every input. Its `same_statement` lemma transports witnesses and constants in both directions without invoking the rank bound. Its `budget_iff` lemma relates the tree directly to `LogRank.Protocol` without a finiteness hypothesis. The final application takes the released theorem back to the reference type.

[DeclarationInventory.lean](../scripts/DeclarationInventory.lean) inspects each entry of the private module data, including occurrences of generated lemmas with the same name. The [module table](declarations.tsv) counts entries. The [root table](roots.tsv) instead counts distinct constants reachable through types and values, including the root. For example, `LogRank.tangent_bound` reaches 63,024 constants overall, of which 10,042 are first-party constants in 895 project modules. This is a term-dependency count. Building a module also loads declarations that its final theorem never uses.

| Scope | Entries | Distinct names | Theorem entries | Definition entries | Inductives, constructors and recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| Frozen v39 | 41,480 | 41,226 | 31,466 | 8,649 | 1,365 |
| Two specification modules | 57 | 57 | 30 | 22 | 5 |
| Combined | 41,537 | 41,283 | 31,496 | 8,671 | 1,370 |

Across different modules, 179 [generated names](repeated-names.tsv) contribute 254 extra occurrences. All types agree. In [two cases](proof-equality.tsv) the stored proof expressions for the same generated equation differ syntactically. In both cases Lean's kernel confirmed definitional equality. The inventory checks the actual body of every ordinary theorem or definition in its loaded environment, 40,128 bodies in total. It includes dependencies from the alternate proof expressions when computing the axiom union. The five check scripts are outside the libraries being counted.

There is a distinction between a source declaration and code generated for execution. The [pinned elaborator](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Elab/PreDefinition/Basic.lean#L262-L276) emits internal recursion helpers marked `DefinitionSafety.partial`. The [helper list](generated-helpers.tsv) records 37 in v39 and two for the new evaluator and depth. These 39 entries are included in the definition counts. Each has the compiler-generated name and a safe logical parent. No regular project term refers to one, and none occurs in the ten headline dependency closures. The scan found zero user-written `partial` declarations. The loaded libraries contain zero local axioms, zero declarations flagged `isUnsafe` and zero entries of kind `opaqueInfo`.

The five checks were also compiled as separate modules in a temporary directory. Their command outputs matched the original receipts. The protocol comparison adds 75 entries, including four analogous compiler helpers for the two tree translations, evaluation and depth. The exact communication proof adds 52 entries, including 27 theorems and no such helper. The three other scripts print diagnostics without adding declarations. The kernel accepted all 102 ordinary definition and theorem bodies in these five modules. Their logical dependencies reach only the same three axioms and no partial or unsafe declaration. The 127 script entries are separate from the 41,537 library entries.

## Exact communication as a separate check

The [supplementary proof](../scripts/ExactCommunication.lean) for Corollary 24.2 is a check script. It is independent of the two new library modules and never enters the frozen `Solution` dependency graph. Run `python3 scripts/check_paper.py --replay-exact` after a build. This compiles the extra file in a temporary location, replays it with `leanchecker --fresh -v` and checks all the indexed names, including 16 in that file. The two library censuses above exclude this script.

- [`Protocol`](../scripts/ExactCommunication.lean#L166) uses finite-dimensional complex coefficient matrices. Rows are pairs of Alice's input and a private basis index. Columns are the corresponding pairs for Bob. Initially each input block is the same nonzero matrix `S`. It need not have rank one. Local isometries preserve the input labels and may depend on them. A qubit changes sides by reindexing a Boolean tensor factor. At the end a local linear readout retains precisely the blocks with answer one. An exact output projector is such a readout. The [one-bit example](../scripts/ExactCommunication.lean#L317) realizes every Boolean function when Alice's input is a single bit.
- [`Protocol.rank_bound`](../scripts/ExactCommunication.lean#L195) tracks the rank of the entire state and the rank of its restriction to the one-inputs. The restriction commutes with each local isometry. Moving the qubit splits the matrix into two zero-padded slices in either direction. Its rank can grow at most twofold on the forward step and at most twofold on the return. The terminal readout cannot increase rank.
- [`rank_bound`](../scripts/ExactCommunication.lean#L235) identifies the initial restricted matrix as the Kronecker product of the complexified zero-one matrix and `S`. Rank multiplicativity and preservation of real rank under complexification are checked for rectangular matrices. Cancelling the positive rank of `S` gives the exponent `2q` for a budget of `q` qubits.
- [`at_zero`](../scripts/ExactCommunication.lean#L267) uses the rank-plus-one protocol to handle zero communication. [`deterministic`](../scripts/ExactCommunication.lean#L280) proves the positive-cost estimate and an additional weaker all-cost estimate, using the original proof's minimum common-output depth `LogRank.PaperAudit.D`. These three results and `one_bit_input` each report exactly `[propext, Classical.choice, Quot.sound]`.

The formal input is a finite coherent protocol with a fixed schedule and exact readout. The physical interpretation, purification of local operations and passage to that convention are described in the paper. The statement does not address approximate protocols, unbounded-dimensional resources or free communication.

## Pins and reproduction

Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, with Lake `5.0.0-src+611c117`. The [manifest](../lake-manifest.json) fixes all nine packages. Each local checkout was clean, with the expected origin and HEAD. A second check compared bytes, symlink targets and executable bits on all 10,384 tracked dependency files against the corresponding Git objects. All matched. Mathlib's `v4.36.0` tag resolves to the listed commit.

| Package | Commit |
| --- | --- |
| mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| plausible | `054b228ce0ac61d767c6e71ba73a24728f191b72` |
| LeanSearchClient | `4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9` |
| importGraph | `8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0` |
| proofwidgets | `2f0f3520daeac2d9310ff25b7a877a0e5cdaa203` |
| aesop | `66ff77cf0c4c898799e4b94d14db55f7a02d0c5a` |
| Qq | `ff055a2fcc835935e0ae607339b455a5f5896b4b` |
| batteries | `b4b25a3886a16daacaf6615c2eea7170a6e8f458` |
| Cli | `50810f72af7618bee62fe9800dc26e806c188703` |

See the [root instructions](../README.md) for the primary commands. After those checks, `python3 scripts/release.py ../log-rank-tangent.zip` packages the verified, committed manifest to a new file. It excludes local build artifacts. The [separate statement export](PALOMAR.md) has its own checks and does not replace the canonical proof archive.
