# Breaking the Polynomial Barrier for the Log-Rank Conjecture

**Sarim Sarfraz and GPT-6.3 Astra**

[Read the paper (PDF)](paper/tangent-log-rank.pdf) · [See the theorem in Lean 4](SpecAudit.lean#L47-L54) · [Verify the proof](#verify-the-proof)

**We prove that $r^{o(1)}$ bits of deterministic communication suffice for every finite Boolean matrix of real rank $r$.** This improves the recent cube-root bounds of $r^{1/3+o(1)}$ bits.

## The log-rank conjecture

For a Boolean matrix $M$ of real rank $r$, one party knows a row index and the other knows a column index. The deterministic communication complexity $D(M)$ is the minimum worst-case number of bits they must exchange for both to learn the entry.

A protocol that uses at most $d$ bits partitions $M$ into at most $2^d$ rectangles on which the answer is constant. Each contributes a matrix of rank at most one. Summing these matrices gives $r \le 2^{D(M)}$, or equivalently $\log_2 r \le D(M)$ for $r \ge 1$.

In 1988, [Lovász and Saks](https://doi.org/10.1109/SFCS.1988.21924) asked whether this lower bound is tight up to a polynomial. In other words, does $D(M) \le (\log(2+r))^{O(1)}$ always hold? **This remains open.**

## Our result

For every finite Boolean matrix $M$ of real rank $r$, we prove

$$
D(M) \le \exp\left(C(\log(2+r))^{1-c}\right) = r^{o(1)}
$$

for absolute constants $C$ and $c$, with $C$ positive and $c$ strictly between zero and one. The bound eventually falls below $r^{\varepsilon}$ for every fixed positive $\varepsilon$. It still grows faster than every fixed power of $\log r$.

### How the general bounds compare

| Work | Upper bound on $D(M)$ |
| --- | --- |
| [Lovett](https://arxiv.org/abs/1306.1877) | $O(\sqrt{r}\log(2r))$ |
| [Sudakov and Tomon](https://arxiv.org/abs/2311.18524) | $O(\sqrt{r})$ |
| [Cogentic, Google Research](https://github.com/google-research/google-research/blob/4a7bc8ab0bc770e71a259b7966c500496b99010a/cogentic_research_papers/logrank_conjecture/paper.pdf) | $O(r^{0.499995})$ |
| [Song and Zhang](https://hexagonmath.org/pdf/2612.01226v1) | $O(r^{1/3}\log^7(2r))$ |
| [Wu and Peng](https://github.com/zxcipo753/log-rank-trace-norm-sub-one-third/blob/ccc8e70802444f18611a96e798713cd194929229/main.tex#L36-L48) | $O(r^{1/3}\log^{13/3}(2r))$ |
| **This work** | $\exp(C(\log(2+r))^{1-c}) = r^{o(1)}$ |

All bounds are asymptotic. See the [source notes](docs/CITATION_AUDIT.md) for the versions of the recent manuscripts used here.

## Verify the proof

On macOS or Linux, paste this line into a terminal in a folder that doesn't already contain `log-rank`.

```bash
git clone --depth 1 https://github.com/sarimsarfraz/log-rank.git && bash log-rank/verify.sh
```

Already have a clean copy? Run **`bash verify.sh`** from its top folder.

You need Git, Bash, Python 3.10 or later, curl, tar and an internet connection. Allow about 25 GB of free space and a few hours for the first run. The script downloads the right version of Lean if needed.

It builds the entire proof, rechecks it in a fresh Lean process and checks six results with a second proof checker. Look for **`All Lean checks passed.`** followed by the commit you verified. The full log is in `.lake/verification.log`.

<details>
<summary>What exactly does Lean prove?</summary>

[SpecAudit.lean](SpecAudit.lean#L13-L54) states the bound for zero-one matrices using ordinary real rank. The theorem also holds for any two distinct real output values, with rank measured in that encoding. The [paper-to-Lean guide](docs/PAPER_TO_LEAN.md) links each section of the paper to the corresponding proofs.

The [reproduction guide](docs/REPRODUCE.md) lists the individual checks and the separate sandboxed Linux Comparator run in CI. The [verification notes](docs/VERIFICATION.md) explain what each check establishes.

| Dependency | Version | Commit |
| --- | --- | --- |
| [Lean](lean-toolchain) | 4.36.0 | `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| [Mathlib](lake-manifest.json) | 4.36.0 | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |

</details>

## Credits

Sarim Sarfraz initiated and coordinated the research. GPT-6.3 Astra discovered the proof. A separate Astra session read the drafts and formalized the argument in Lean 4. Antigravity and Codex helped check the formal statements. Codex also helped edit the paper and write supplementary proofs.

[LaTeX source](paper/main.tex) · [Citation](CITATION.cff) · [Apache 2.0 license](LICENSE)
