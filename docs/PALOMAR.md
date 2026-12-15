# Comparator preparation

The [paper](../paper/tangent-log-rank.pdf), *Breaking the Polynomial Barrier for the Log-Rank Conjecture*, credits Sarim Sarfraz and GPT-6.3 Astra. Sarim Sarfraz is the human author and responsible maintainer in [formalization.yaml](../formalization.yaml). The [registry policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/948d98a183daabdf3936c9524d3900ebe896d790/CONTRIBUTING.md#L516-L523) reserves these fields for humans. The metadata records the AI contribution in the description, source note and automation methods. The [Apache-2.0 license](../LICENSE) is included in both layouts. No publication or submission is authorized.

## Why there are two layouts

The [frozen Challenge](../Challenge.lean) introduces 19 concrete definitions, inductives and abbreviations. It has four Mathlib imports and no theorem stubs. The proved statements are compiled in the [Solution](../Solution.lean) import graph. A Comparator challenge must also **state the theorems that it asks the solution to prove**. Pointing a registry at this frozen checkout as-is would leave those theorem declarations out of its trusted module.

Use [the export script](../scripts/prepare_palomar.py) to generate the separate layout. The root [comparator.json](../comparator.json) describes that layout. From the verified repository root, choose an unused sibling filename.

```sh
python3 scripts/prepare_palomar.py --statement ../challenge-for-review.lean
python3 scripts/prepare_palomar.py ../log-rank-palomar.zip
```

The ZIP has a project root at its top level. Its `Challenge.lean` is the trusted specification. Its `FrozenDefinitions.lean` is byte-identical to this repository's `Challenge.lean`. Thirteen direct import lines in the solution library are redirected to `FrozenDefinitions`. The solution side never imports the trusted statement. The five deliberate placeholders reside only in the exported statement, as allowed by the [submission specification](https://github.com/PalomarRegistry/PalomarPolicy/blob/948d98a183daabdf3936c9524d3900ebe896d790/CONTRIBUTING.md). They are excluded from the v0.4 metadata's unresolved proof count. The main proof repository has zero placeholders in any Lean file.

| Source | Physical lines | Bytes | SHA-256 |
| --- | ---: | ---: | --- |
| Frozen definitions | 133 | 5,751 | `812adf9a6ca9cd4ba1bf9c230757a03cc7ff7d4ded7807a7f70777dd9a77f71f` |
| Exported challenge | 272 | 11,127 | `8aaea54ee068c7a49c6713fcc47fb4053afb7e9fd6bb66fa9c091738bf95d8c2` |

Both are within the registry's 1,000-line and 100-KiB limits. Both directly import only these Mathlib modules.

- `Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality`
- `Mathlib.Analysis.SpecialFunctions.Pow.Real`
- `Mathlib.Data.Nat.Log`
- `Mathlib.LinearAlgebra.Matrix.Rank`

The local comparison found 4,627 upstream modules in the trusted import closure, all from Lean and the pinned Mathlib dependency tree. The official source inspection routines found no issues among 3,229 first-party Lean files in the proof archive or 3,225 in the export. The export adds a definitions module and omits the five development check scripts. The maximum length is 2,120 lines in `Solution.lean`. No Lean file is a symlink. Both inventories exclude dependency checkouts and build products.

## Article and comparison scope

The Lean session read discovery drafts. The attached paper presents the general result. The metadata therefore uses `formalizes` for this source, with the broader archive discussed in the [export narrative](COMPARISON.md). The proof does not rely on any third-party log-rank library. The source-based designation describes the route from manuscript to Lean and makes no assertion about who was first.

The five selected declarations do not directly compare `LogRank.TangentAudit.Transcripts.direct`. The canonical [second checker](../scripts/second-kernel.sh) includes it. The paper also identifies the separate exact-communication script. Those checks are different from the registry’s selected declaration list.

## Exact comparison boundary

| Theorem in the two environments | Purpose |
| --- | --- |
| `LogRank.challenge` | Full frozen conjunction, with `TangentBound` in fifth position |
| `LogRank.tangent_bound` | General theorem with injective real encodings and joint laws |
| `LogRank.tangent_literal` | Matrices with either of two real entries |
| `LogRank.tangent_zero_one` | Literal zero-one minimum-cost version on nonempty sides |
| `LogRank.PaperAudit.attainable` | Existence proof supplied to `Nat.find` in the least-cost definition |

The registry reserves `definition_names` for definitions **whose values are intentionally omitted** from the challenge. Here every definition has its body, so that array is empty. Comparator follows the dependencies of the five compared types. The local comparison explicitly observed all of the following concrete names under `LogRank`.

| Part | Names |
| --- | --- |
| Encodings, rank and Fourier vocabulary | `sign`, `additionMatrix`, `coeff`, `support`, `sparsity`, `RankIdentity`, `Cube` |
| Trees and additive assertions | `ParityTree`, `CharacterTree`, `Protocol`, `XorSubpower`, `AbelianSubpower`, `XorLifting` |
| General statements | `JointRectangle`, `tangentRate`, `TangentBound`, `GeneralSubpower`, `scaleRate`, `ScaleBound` |

The trusted source also includes the tree and literal-matrix vocabulary for the two minimum-cost statements. Two numeral instance proofs retain their original names so that elaborating the type declarations in a single file preserves the original constants. The source is short enough for direct inspection.

## Local evidence and its limits

Run `python3 scripts/check_comparison.py` after the regular build. It elaborates the generated specification as `Advertised` in a temporary directory, so it can live beside the frozen module of the same original name. It compares all five theorem types, their concrete dependencies and the permitted axiom set against the actual checked solution. The test passed stock Lean 4.36.0's `Lake.Check.compareAt` and `Lake.Check.checkAxioms`, with 23,549 constants on the statement side and 77,080 on the proof side for the selected roots and primitives. The three permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Expected placeholder and auxiliary-name warnings on the generated statement are separate from the clean proof build.

The macOS command `lake comparator --config=comparator.json` exited with code 2 because its sandbox requires Linux namespaces and `bwrap`. The diagnostic exercises local library functions. It does not run the CLI export pipeline, verify the rendered statement size, run the independent registry kernels or perform editorial review. No sandbox bypass was used.

## Linux verification

The [manual workflow](../.github/workflows/verify.yml) uses separate Linux runners for the canonical proof and the comparison. The workflow has no push or pull-request trigger. The comparison job checks namespace support, regenerates the statement layout and verifies its 3,225 Lean members. The SHA-256 of the ordered Lean manifest is `3ebde3550f19f6d797a31400b141768ed13c3319aff3a8cb4fc56fdaf6ea50b9`. Each line consists of the lowercase SHA-256, two spaces, the relative path and a newline, sorted by path.

The job builds the exported `Challenge` and proof modules in that layout, replays `Solution` in a fresh environment and invokes `lake comparator --config=comparator.json`. Both the process result and the explicit success message must agree. These jobs write no registry records and upload no artifacts. A successful stock CLI run would still leave the registry's own rendering, independent checkers and review outstanding.

## Remaining checks for an authorized future release

- Keep the proof archive and registry layout distinct. Review the generated statement, compare its five types to the declarations above and check the import redirections. Never add the trusted stubs to the frozen proof tree.
- Confirm the human contact, contributor roles, model provenance, references and scope of the [Apache-2.0 license](../LICENSE) before any future distribution. Keep all metadata and hashes synchronized when the files change.
- On a supported Linux host with namespaces enabled, use a separate extraction and the pinned Lean and Mathlib dependencies. Build with `lake build`, replay `LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v Solution` and run `lake comparator --config=comparator.json` there. Confirm the rendered challenge fits the current per-file limit and recheck source, metadata and dependency rules.
- Only after explicit publication authorization, use a reviewed public commit of the separate layout. Record the full commit, exact configuration path and external check results. Public visibility alone cannot satisfy these conditions.

## Reference versions inspected

- [Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/tree/948d98a183daabdf3936c9524d3900ebe896d790) and [template](https://github.com/PalomarRegistry/PalomarTemplate/tree/2891de4c48955af824969a263d31b25e7a9a1406)
- [Palomar submission checks](https://github.com/PalomarRegistry/PalomarSubmission/tree/e54accd4d2753bddebc7a485cad6f6ca73ec6df5) for the source and metadata rules and the toolchain floor
- [Formalization schema v0.4](https://github.com/mathlib-initiative/formalization.yaml/tree/99c678e569c7c4c0772db297c5ddd5e4c9b6322e)
- [Stock Lake comparison code](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/lake/Lake/Check)
