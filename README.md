# Breaking the Polynomial Barrier for the Log-Rank Conjecture

**Lean 4 formalization and article**

**Sarim Sarfraz and GPT-6.3 Astra**

Sarim Sarfraz is the human maintainer. GPT-6.3 Astra is the autonomous AI reasoning system credited for discovery and formalization. See [scope and provenance](#scope-and-provenance).

[Article (PDF)](paper/tangent-log-rank.pdf) · [LaTeX source](paper/main.tex) · [Short statement audit](SpecAudit.lean) · [Paper-to-Lean guide](docs/PAPER_TO_LEAN.md) · [Verification record](docs/VERIFICATION.md)

Let $f:X\times Y\to\{0,1\}$ be total on finite sets and let $g$ send its two outputs to distinct real numbers. Take $r$ to be the ordinary real rank of the matrix with entries $g(f(x,y))$. There are absolute constants $C>0$ and $0<c<1$ such that

$$
D(f)\le B(r)=\exp\!\left(C(\log(2+r))^{1-c}\right).
$$

Here $D$ counts bits in a deterministic binary protocol whose leaf gives both parties the answer. The logarithm is natural. **One protocol works before the distribution is chosen.** For every joint probability law on the inputs, at least one monochromatic transcript rectangle has mass at least $2^{-B(r)}$. The inputs may be correlated.

The constants are existential. This gives $r^{o(1)}$ cost as the rank increases. The **polylogarithmic Lovász–Saks conjecture remains open**. In particular the estimates give no practical crossover rank.

## A 60-second statement audit

1. Read the [tree, depth and evaluator](SpecAudit.lean#L13) and [textbook theorem](SpecAudit.lean#L47). An internal node queries only the speaker's private input. It selects one of two subtrees. The theorem quantifies over every real zero-one matrix and uses Mathlib's `Matrix.rank`. No project definition occurs in its statement apart from this new tree and its two operations.
2. Compare [`Protocol`](Challenge.lean#L48) and [`JointRectangle`, `tangentRate` and `TangentBound`](Challenge.lean#L96). In `Protocol` the natural number is a budget, so a leaf may have unused bits. Both constants precede the inputs, encoding and function. Rank is computed after encoding. There is no product-law restriction.
3. Follow [`LogRank.tangent_bound`](LogRank/TangentRun/Complete.lean) to [`LogRank.challenge`](Solution.lean#L210), where `TangentBound` is the fifth conjunct. The proof in [`SpecAudit.lean`](SpecAudit.lean) converts the budgeted protocol to a tree. The independent definition tests the specification. The proof reuses the main development.

The [two explicit settings](SpecAudit.lean#L8) disable `autoImplicit` and `relaxedAutoImplicit` throughout the textbook proof. After a build, `lake env lean SpecAudit.lean` prints the two axiom reports. The minute is a reading guide. Building the dependencies and replaying the proof take longer.

The [expanded Lean output](docs/expanded-statements.txt) includes the rank definition and the ten headline statements. A [supplementary proof](scripts/ProtocolEquivalence.lean) identifies the two independently written tree types by mutually inverse maps preserving every output and the exact depth. It also proves equivalence with the budgeted protocol for every function and budget.

## Other formulations and consequences

| Statement | Where to check it |
| --- | --- |
| A common transcript partition for all joint laws, with inputs in arbitrary universes | [`LogRank.TangentAudit.Transcripts.direct`](LogRank/TangentAudit/Transcript.lean) |
| Literal two-value matrices, and a zero-one minimum-cost formulation for nonempty sides | [`LogRank.tangent_literal` and `LogRank.tangent_zero_one`](LogRank/TangentRun/Complete.lean) |
| A simple graph with adjacency rank $r$ satisfies $\chi(G)\le 2^{B(r)}$. Color a vertex by the transcript on its diagonal pair. | [`textbook_coloring`](SpecAudit.lean#L95) |
| Products, including finite-group multiplication. The named theorems use the sign encoding. Apply the main theorem directly for other encodings. | [`LogRank.tangent_groups` and `LogRank.tangent_products`](LogRank/TangentRun/Universal.lean) |
| For $k\ge 1$ output letters with distinct real codes, cost is at most $\lceil\log_2 k\rceil B((1+r)^{k-1})$, with the corresponding rectangle guarantee. | [`LogRank.tangent_finite_outputs`](SpecAudit/FiniteOutputs.lean) |
| With exact quantum cost $q\ge1$, rank is at most $2^{2q}$, hence $D(f)\le\exp(C'q^{1-c})$. At $q=0$ two classical bits suffice. | [Corollary 24.2](paper/tangent/consequences.tex#L40), [finite coherent protocol check](scripts/ExactCommunication.lean) |

Empty input sets and ranks zero and one are addressed in the [opening section](paper/tangent/introduction.tex). A constant output costs zero. The rank of the zero-one matrix and the rank of its sign encoding may differ by one. Neither is the minimized rank of a sign pattern.

## Reproduce the verification

Use the repository root, the [pinned toolchain](lean-toolchain), Git and Python 3.10 or later. On a **new checkout** without dependencies, `python3 scripts/verify.py --cache` asks Lake for the Mathlib cache needed by the proof graph. Skip this provisioning step when the packages and cache are already available.

```sh
lake build
python3 scripts/verify.py
LEAN_NUM_THREADS=1 lake env leanchecker --fresh Solution
```

The default build includes both specification modules. The separate [matrix argument for exact quantum communication](docs/VERIFICATION.md#exact-communication-as-a-separate-check) uses finite coherent protocols with a fixed schedule and a shared pure state. The paper check compiles it outside the frozen proof graph. The verifier checks the sources, builds, inspects the headline axiom lists, runs the declaration audit and replays `Solution` with `--fresh -v`. It records a machine-local receipt in `.lake/verified.json`. The last command above repeats the kernel replay independently. To check the extra modules, the package revisions and the article index, run

```sh
python3 scripts/check_sources.py --packages
python3 scripts/check_paper.py --replay-exact
lake env lean scripts/PrintStatements.lean
lake env lean scripts/ProtocolEquivalence.lean
lake env lean scripts/DeclarationInventory.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh SpecAudit
LEAN_NUM_THREADS=1 lake env leanchecker --fresh SpecAudit.FiniteOutputs
```

The [Linux workflow](.github/workflows/verify.yml) is manual. It checks the selected commit in two clean jobs. One builds and replays the proof and audits. The other generates the separate Comparator layout and checks it with the sandboxed Linux CLI. Neither job publishes an artifact.

For another check of the five compared targets **and** the fixed-partition theorem, run the following after the build. The [script](scripts/second-kernel.sh) inventories the selected theorem and axiom declarations, then invokes the toolchain’s `con-ron --verified` on the exported terms. It requires the pinned Lean distribution with `leanexport` and `con-ron` available and temporary disk space for roughly 700 MB of terms. This is a local check. Registry verification runs separately.

```sh
lake env bash scripts/second-kernel.sh
```

For the complete clean-checkout sequence on macOS or Linux, see [Reproduction](docs/REPRODUCE.md). The project’s `comparator.json` describes the **export layout**. Run Comparator at the root of the generated export.

- **Lean 4.36.0** is pinned to `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. [Mathlib v4.36.0](lake-manifest.json) is pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- The frozen `Solution` graph contains **3,222 local modules and 41,480 declaration entries** including generated entries, with 41,226 distinct names. The two specification modules add 57 declarations. The [term census](docs/roots.tsv) counts 10,042 project constants in the dependencies of `LogRank.tangent_bound`, including the root.
- The ten library statements and four supplementary exact communication checks each report exactly `[propext, Classical.choice, Quot.sound]`. The first-party source scan found no proof holes, custom axioms or forbidden evaluation shortcuts. The [compiled inventory](docs/VERIFICATION.md) also explains the generated names and checks that the compiler's recursion helpers are outside all ten proof closures.
- The [verification receipt](verification.json) covers the frozen proof graph and its audit inputs. [SHA256SUMS](SHA256SUMS) covers the release files except itself. Run `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux.

| Item | SHA-256 |
| --- | --- |
| Frozen v39 source ZIP, supplied separately | `0818ed1c2a3e23d889497b1ed940e11a4a98084c1a2765bf4849397fd90bfc41` |
| [Manifest for the 3,222 unchanged proof files](docs/V39_PROOF.sha256) | `03dc625aa3229db535ab5e9a5f7aa9be210790ed7bce2f6004445951fa8a127f` |
| [Textbook audit](SpecAudit.lean) | `f3f1a9229587733da345b39a784bb04bf5c5a737654130c0e5dfde9edd0739be` |
| [Article](paper/tangent-log-rank.pdf) | `e8efa796dc7ce19e408db92d72f1522f0ed55bf2ba882115dfb1f067eff83891` |

## Scope and provenance

The release focuses on the general stretched-exponential theorem defined in [`Challenge.lean`](Challenge.lean), proved in [`TangentRun/Complete.lean`](LogRank/TangentRun/Complete.lean) and read independently in [`SpecAudit.lean`](SpecAudit.lean). The complete v39 import graph remains intact. [STATUS.md](STATUS.md) and [AUDIT_LOG.md](AUDIT_LOG.md) are historical records of that larger development. The accompanying article covers the general theorem and its immediate consequences.

Sarim Sarfraz initiated and coordinated this work. He reports that GPT-6.3 Astra, an AI reasoning system running in persistent mode, discovered the argument autonomously. A separate Astra session had read-only access to the discovery drafts and formalized the proof in Lean 4. Antigravity assisted with specification checking. Codex assisted with mathematical editing, statement comparisons, verification and supplementary proofs. Sarim Sarfraz is the human maintainer. The release makes no claim of external review or established priority.

See the [bibliographic audit](docs/CITATION_AUDIT.md), [formalization metadata](formalization.yaml), [Comparator preparation](docs/PALOMAR.md) and [Apache License 2.0](LICENSE). The separate Comparator layout supplies the trusted statements for a comparison against the unchanged proof. No external review or registry acceptance is claimed.

## License

The project, including the article and its sources, is licensed under [Apache-2.0](LICENSE).
