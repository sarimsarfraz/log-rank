# The concrete family alternative

[FactorSpec.lean](FactorSpec.lean) spells out `LogRank.ConcreteFactor S`. The classical side uses [ClassicalDegreeSpec.lean](../../ClassicalDegreeSpec.lean), including alternating factors and factors of log order at most \(10^5\). The exceptional side uses central quotients of the following ten explicit groups.

| Cases | Exact parameters and definitions |
|---|---|
| \(G_2,F_4,E_6,E_7,{}^2E_6,{}^3D_4\) | [Octonion models](README.md) |
| \(E_8\) | [Adjoint generators](Eight/README.md) |
| \({}^2B_2\) | [Suzuki model](../SuzukiModel.lean), finite field of order \(2^{2m+1}\) |
| \({}^2G_2\) | [Small Ree model](../ReeModel.lean), finite field of order \(3^{2m+1}\) |
| \({}^2F_4\) | [Large Ree fixed group](Ree/README.md), finite field of order \(2^{2m+1}\) |

[Factors.lean](Factors.lean) derives `ManySeparated S ∧ FewDifferences S` for each of the exceptional cases. It then proves `ExceptionalFactor.quadratic` and `ExceptionalFactor.structural`. The order bound for every ordinary faithful complex unitary representation of positive degree \(d\) is \(\log |S|\le10^6\log^2(2d)\), with smaller constants in the individual constructions.

[Protocol.lean](Protocol.lean) proves `LogRank.concrete_two_thirds : ConcreteTwoThirds`. If the nonabelian simple factors of a finite group \(G\) satisfy this concrete alternative, every Boolean \(f\) on \(G\) yields

\[
D((f(xy))_{x,y\in G})\ \le\ 
\exp\!\left(10^{23}\log^{2/3}(2r)\right)
\]

where \(r\) is the real rank of the sign matrix. Groups, dimensions, fields and quotient maps may vary across factors.

**What remains conditional.** `LogRank.ConcreteClassification` states that every finite nonabelian simple group meets this alternative. It is a hypothesis of `LogRank.finite_group_of_concrete_classification`. This does not establish classification, the required identifications with other presentations, or the unconditional bound on arbitrary finite groups. The factor hypothesis tests nonabelian simple quotients of subnormal subgroups. Showing that a particular ambient group has the required factors is distinct from verifying its own order bound.

