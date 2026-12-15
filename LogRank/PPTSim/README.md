# Exact one-way simulation of total Boolean tables

Import `LogRank.PPTSim.Main` and open `LogRank.PPT`. The input to this argument is `ProductBound`, the product-of-Holevo information bound for a coupling. All logarithms in the entropy calculation are natural.

| Theorem | Result |
| --- | --- |
| `Sim.simulation` | Given `ProductBound`, proves the row and column bounds of `Simulation` in `PPTSpec`. |
| `Sim.protocols` | Gives a common integer bit length for two exact one-way protocols, with an explicit bound in terms of the dimensions and the advantage. |
| `Sim.one_way` | Given `ProductBound`, proves `Sim.OneWay` for dimensions at most `2^a` and `2^b`. |
| `Sim.total` | Packages both `Simulation` and `Sim.OneWay`. |
| `Sim.ordered_tests` | Bounds the Shannon entropy of any law on ordered labels when diagonal scores are at least 0.99 and scores below the diagonal are at most 0.01. |

The row and column logarithms are each at most
`(4096 / γ^4) log(2d) log(2D)`. In qubits each direction costs at most
`(8192 log(2) / γ^4) (a+1)(b+1)` bits. A witness of `Sim.Sends f k` consists of a function encoding a row input into `Fin k → Bool`, a decoder with the other player's input, and exact correctness on every pair. The decoder may return false on unused codewords.

## How to follow the proof

1. `Compare` and `Charge` use the [squared test](../PPTMessage/README.md). For each pair of distinct labels, at least one cross score differs from the corresponding diagonal score by at least `2γ`. The coupled mean squared difference is at most `γ²/8`, so symmetry bounds the mismatch probability by `1/16`. The Holevo cost of two copies of the first message is at most twice the original cost.
2. `Diagonal` multiplies the product law by `n` on the diagonal. If each marginal atom is at most `1/n`, this comparison weight has total mass at most `2 - 1/n`. The log-sum inequality then bounds `log n` by four times the coupling information for `n ≥ 2`.
3. `Order` compares a law to weights `1/(r(r+1))`, where `r` counts all labels of at least the given probability. This convention includes ties. It yields `H ≤ 2 E log r + log 2`. When every atom is at most half, the last term can be absorbed into another `2 E log r`.
4. `Flat`, `Mixture`, `Layer` and `Ordered` repeatedly remove the smallest positive mass from each supported label. This writes a law as a mixture of a uniform law and a residual law of smaller support. Ranks of surviving labels stay unchanged. Concavity of Holevo information combines the uniform estimates. `Monotone` gives the general ordered case with the additive constant.
5. `Cut` and `Cells` repeatedly remove the smaller nonempty answer class of a distinguishing column until a singleton remains. Any two cells are distinguished by the column of the earlier cell. The proof records this pairwise property directly. Every cell has size at most half the parent size.
6. `Distribution`, `Separation` and `Rows` pass to mean messages on the cells. The preceding entropy estimate now has no additive cost. The cell Shannon entropy equals the parent log size minus the average child log size. The Holevo information equals the entropy of the parent mean minus the average entropy of child means. These identities make induction telescope. Selecting a representative of each distinct row and exchanging players gives both bounds.
7. `Binary` and `Protocols` convert each table bound into an encoding by an injection of the finite image into binary words. The argument includes empty tables and dimension bounds with slack.

For a targeted build, run `lake build LogRank.PPTSim.Main` under the project environment.
