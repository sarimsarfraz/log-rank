# Odd ratios in the top coefficients of a two-valued polynomial

Import `LogRank.TransversalExtra.Mixed`. The real-coefficient statements
are in [Spec](Spec.lean). They use the same definitions as
[TransversalParity](../TransversalParity/README.md).

Suppose a square-free polynomial of degree at most d has two possible
real output values on the Boolean subcube of d disjoint triples.
Assume the nonzero degree-d terms on this subcube are exactly the
$3^d$ full transversals. For $1\le d\le16$, two top coefficients must
have a ratio that is **not a ratio of two odd integers**. In particular,
arbitrary signs cannot realize a common positive magnitude.

| Theorem in `LogRank.Transversal` | Conclusion |
|---|---|
| `modulo_four_twenty` | Through degree 20, an integral bit polynomial cannot have top residues 2 on the transversals and 0 elsewhere modulo 4. |
| `modulo_eight_sixteen` | Through degree 16, top residues 4 on the transversals and 0 elsewhere modulo 8 are impossible. |
| `mixed_valuation` | Through degree 16, if all transversals occur and all other top coefficients are divisible by 8, then at least one of 2, 4, 8 divides some but not all transversal coefficients. |
| `mixed_sixteen` | Gives the real-coefficient odd-ratio obstruction above. |
| `equal_sixteen` | Rules out a common positive magnitude through degree 16. |

The integral statements concern polynomials with values in $\{0,1\}$.
The ratio result uses a common nonzero scale for all nonconstant
coefficients. It is a necessary condition for general magnitudes.
The complete obstruction through degree seven, including additional
degree-d terms, is in [TransversalEnergy](../TransversalEnergy/README.md).

## Layer bounds

Keep the integer Walsh coefficients $A(U)$ of TransversalParity. At
codimension $m=d-|U|$, let $E_m$ count the energy $A(U)^2$ over
**all** subsets with $0<|U|<d$ at this codimension.
[Faces](Faces.lean) counts the partial transversals at this level as

$$ h_m = 3^{d-m}\binom{d}{m}. $$

[Slice](Slice.lean) charges the sum of squares on all j-step extensions
of such partial transversals to at most
$\binom{d-m+j}{j}E_{m-j}$ when $j<m<d$.
The totals $E_i$ for distinct indices come from disjoint sets.

For residue 2 modulo 4 the first interpolation formula for a partial
transversal $V$ is $(1-m)A(V)+U_1(V)\equiv 2\pmod4$, where $U_j$ sums A
on j-step extensions. On an odd layer the first term vanishes modulo 4
since every A is even. [Pair](Pair.lean) combines each even layer m
with its successor to obtain

$$ 4(h_m+h_{m+1})\le (d-m+1)(E_{m-1}+E_m). $$

[Twenty](Twenty.lean) checks that m equal to 2, 4, 6, 8, 10 already
requires more energy than $4^{d-1}-4\cdot3^d$ when d is 18, 19 or 20.

## A stronger local estimate modulo eight

[Doubled](Doubled.lean) proves that, when all top bit coefficients
are divisible by four, $A(T)=0$ implies $4\mid U_1(T)$ for every T
below the top. This also holds for sets containing two labels from the
same triple. In the interpolation formula for the residue 4 modulo 8,
if $A(V)$ and all its immediate extensions vanish, the sum on its
second layer is 4 modulo 8. One nonzero entry by itself costs at
least 16 in squared energy. If there are two distinct nonzero entries,
choose a label belonging to only one. Split that layer according to
membership of the label. Both sums are divisible by four. Each group
contains a nonzero entry and all entries are even, so each costs at
least eight. If one of the first two layers was already nonzero its
weight four suffices.

[Modulo](Modulo.lean) therefore gives, for $2<m<d$,

$$ 16h_m \le 4E_m + 4(d-m+1)E_{m-1}
                 + \binom{d-m+2}{2}E_{m-2}. $$

For d equal to 16, take m from 3 through 6 with weights 95, 51, 89,
83 respectively. No energy coefficient exceeds 10000. The resulting
lower bound exceeds the available $4^{15}-16\cdot3^{16}$.
[Mixed](Mixed.lean) combines these bounds with the earlier parity
obstruction and excludes the remaining case of all transversal
coefficients divisible by eight by the top energy alone.
