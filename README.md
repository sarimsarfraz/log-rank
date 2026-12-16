# Breaking the Polynomial Barrier for the Log-Rank Conjecture

**Sarim Sarfraz and GPT-6.3 Astra**

[Read the paper (PDF)](paper/tangent-log-rank.pdf) · [See the theorem in Lean 4](SpecAudit.lean#L47-L54) · [Reproduce the checks](docs/REPRODUCE.md)

Alice and Bob share a table of zeros and ones. Alice is given a row, Bob a column. How many bits must they exchange for both to learn the entry at the intersection?

If the table has rank $r$ over the real numbers, they can agree in advance on $r$ columns that determine the rest of each row. Alice sends those $r$ bits from her row. Bob works out the entry in his column and sends one bit back. That takes $r+1$ bits.

**We prove that the number of bits needed grows more slowly than any fixed positive power of the rank.** Even $r^{1/100}$ bits suffice for all sufficiently large $r$, regardless of the size of the table.

## The result

For a finite Boolean matrix $M$ of real rank $r$, let $D(M)$ be the fewest bits Alice and Bob need to guarantee a correct answer on every input using a deterministic strategy. We prove

$$
D(M) \le \exp\left(C(\log(2+r))^{1-c}\right) = r^{o(1)}
$$

for universal constants $C$ and $c$, with $C$ positive and $c$ strictly between zero and one. The bound also holds if we replace zero and one with any two distinct real numbers and take the rank of the resulting matrix.

The Lovász–Saks log-rank conjecture asks whether a fixed power of $\log(2+r)$ always suffices. **That question remains open.**

## Checking the proof

[SpecAudit.lean](SpecAudit.lean#L13-L54) defines the questions Alice and Bob can ask and states the bound in Lean. The [paper-to-Lean guide](docs/PAPER_TO_LEAN.md) links each section of the paper to the corresponding proofs.

<details>
<summary>Run the Lean checks locally</summary>

With Git, Python 3.10+, Bash and elan installed, run these commands from the repository root.

```bash
source scripts/env.sh
python3 scripts/verify.py --cache
lake build
python3 scripts/verify.py
```

The [reproduction guide](docs/REPRODUCE.md) covers the full checks, including a second proof checker and the Linux Comparator. See the [verification notes](docs/VERIFICATION.md) for what each check establishes.

| Dependency | Version | Commit |
| --- | --- | --- |
| [Lean](lean-toolchain) | 4.36.0 | `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| [Mathlib](lake-manifest.json) | 4.36.0 | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |

</details>

## Credits

Sarim Sarfraz initiated and coordinated the research. GPT-6.3 Astra discovered the proof. A separate Astra session read the drafts and formalized the argument in Lean 4. Antigravity and Codex helped check the formal statements. Codex also helped edit the paper and write supplementary proofs.

[LaTeX source](paper/main.tex) · [Citation](CITATION.cff) · [Apache 2.0 license](LICENSE)
