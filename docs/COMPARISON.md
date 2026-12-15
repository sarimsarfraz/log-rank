## What the five declarations say

The input is a finite total Boolean matrix. Alice has its row, Bob its column. At each node the speaker sends one bit using only the speaker's input and the previous transcript. Both parties read the answer at a leaf. D denotes the least worst-case depth. Rank always refers to the ordinary real rank of the chosen encoding.

1. **`LogRank.tangent_bound`.** For some absolute C > 0 and 0 < c < 1, depth is at most B(r) = exp(C (log(2+r))^(1−c)) for every matrix and every injective real encoding of its bits. For every joint law on the two inputs there is a monochromatic rectangle of mass at least 2^(−B(r)). The natural logarithm and the shift by two handle small ranks.
2. **`LogRank.tangent_literal`.** Start with a matrix whose entries belong to a given pair of distinct real values. The function tests equality with the second value. Its minimum depth satisfies the same form of estimate. For every law the monochromatic rectangle can have both sides nonempty.
3. **`LogRank.tangent_zero_one`.** On nonempty row and column sets, take literal zero-one entries and the usual indicator function. This target states just the minimum-depth bound.
4. **`LogRank.PaperAudit.attainable`.** Every finite Boolean function is computed by some finite binary tree. This witness supplies the existence proof in `Nat.find`, which defines D. Checking it explicitly covers the proof used in that minimum.
5. **`LogRank.challenge`.** This conjunction retains the larger development. The seven components in order are described below.

| Component | Meaning |
| --- | --- |
| `RankIdentity` | On a finite Abelian group, the sign matrix of f(x+y) has real rank equal to the number s of nonzero complex Fourier coefficients of the sign encoding of f. |
| `XorSubpower` | For every ε > 0, the parity decision-tree depth on a binary cube is at most C(ε) s^ε. A query is an additive map to the two-element group. |
| `AbelianSubpower` | For each ε > 0 a uniform C(ε) bounds character-query cost k by C(ε) s^ε. Each character costs the ceiling of log base two of its order. Both players can compute f(x+y) in 2k bits, at most 2 C(ε) r^ε for the corresponding sign rank. |
| `XorLifting` | A D-bit protocol for f(x+y) on the binary cube gives a parity tree of depth at most C(D+1) log⁴(2s). This holds for any valid D, including the least one. |
| `TangentBound` | The general estimate in the first target above. |
| `GeneralSubpower` | For each fixed ε > 0, communication is at most C(ε) r^ε uniformly over finite Boolean matrices and encodings. |
| `ScaleBound` | A separate proof gives the weaker general rate exp(C log(2+r) exp(−c √log(2+log(2+r)))) and its joint-law rectangle guarantee for absolute positive C and c. |

The general bounds allow empty sides, in which case zero bits suffice and no joint probability law exists. Rank zero is constant on nonempty inputs. Rank one needs at most two bits. Repeated rows and columns are allowed. Changing an injective binary encoding changes the rank by at most one. The constants in the various existence statements need not be identical.

### Comparison with the paper

The paper at `paper/tangent-log-rank.pdf` focuses on the fifth conjunct and its immediate consequences. Section 25 describes the translation. `JointRectangle` allows its rectangle to depend on the law. The full proof also fixes the whole partition before the law, in `LogRank.TangentAudit.Transcripts.direct`. That declaration is proved in the library and is outside these five comparisons. The separate textbook audit and exact quantum model are also outside the comparison. The exact quantum checker ships with the canonical repository only. The extra structured results in the conjunction go beyond the article.

The result is asymptotically smaller than every positive power of rank. The conjectured polynomial in log rank remains open. No practical crossover or priority claim is made. The main proof uses an entropy increment, product witnesses and optimization of a single test that can be reused in later tangent steps. Repeated norm growth conflicts with a polynomial bound at bounded degree.

### Sources and verification

The proof formalizes the project's own argument, first developed in working drafts. The article gives the bibliography. Lovász and Saks posed the question. Nisan and Wigderson provide the rectangle-to-protocol background. Cogentic and Song–Zhang motivate the weighted sign factorization. Wu–Peng supply a more recent rank-only comparison. Green's manuscripts concern structured functions. The Cogentic and Green projects report other Lean developments. Those libraries are not imported here. See the source and related-formalization records in `formalization.yaml` for links. The permitted logical axioms are propositional extensionality, classical choice and quotient soundness. No external mathematical review or registry acceptance is claimed.

Sarim Sarfraz initiated and coordinated the work. He reports that GPT-6.3 Astra, an AI reasoning system in persistent mode, discovered the argument autonomously. A separate Astra session read the discovery drafts and formalized the proof in Lean. Antigravity assisted with specification checking. Codex assisted with editing, comparisons, verification and supplementary proofs. Sarim Sarfraz is the human maintainer. The article credits Sarim Sarfraz and GPT-6.3 Astra. The project uses the Apache-2.0 license.
