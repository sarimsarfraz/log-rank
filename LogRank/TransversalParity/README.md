# Residue obstructions for transversal families

Import `LogRank.TransversalParity.Fifteen`. Statements are in
[Spec](Spec.lean) and [TwoAdicSpec](TwoAdicSpec.lean), in the
`LogRank.Transversal` namespace.

Consider d disjoint triples of coordinates and a square-free polynomial
of degree at most d on their Boolean subcube. Coefficients outside
that subcube are irrelevant. Let F be the family of the 3^d full
transversals, one coordinate per triple. For the residue results,
take outputs 0 and 1, so the bit coefficients b are integers. The
conversion from arbitrary two real output levels is `to_bits` in
[Nine](Nine.lean). It uses alternating differences and a common
nonzero scale on all nonconstant terms.

| Result | Conclusion |
| --- | --- |
| `parity_bound` | Odd extension counts and even maximal coefficients share one Parseval budget. |
| `parity_distance` | For the odd top terms E, 4^d − 1 ≤ 4^(d−1) + card(E △ F) (2^d − 1). |
| `odd_obstruction` | E = F is impossible for every positive d. Additional even top terms are allowed. |
| `mixed_parity` | Through d = 9, if all transversals occur and all other top coefficients are even, the transversal coefficients have both parities. |
| `modulo_four` | Through d = 17, residues 2 on F and 0 elsewhere at degree d are impossible modulo 4. |
| `modulo_eight` | Through d = 15, residues 4 on F and 0 elsewhere at degree d are impossible modulo 8. |
| `equal_fifteen` | Through d = 15, if only transversals can occur at degree d, their magnitudes cannot all equal the same positive number. Signs and the two real output levels are arbitrary. |

The last statement addresses actual two-valued polynomials. The proof
uses more than the opposite-corner cancellation equations, which by
themselves allow equal-magnitude examples in degree seven. The stronger
result for general magnitudes and arbitrary extra terms through d = 7
is in [TransversalEnergy](../TransversalEnergy/README.md).

## Proof

Retain the scaled integer Walsh coefficients from TransversalEnergy,

    A(V) = ∑_{U ⊇ V} 2^(d−|U|) b(U),     ∑_{V ≠ ∅} A(V)^2 ≤ 4^(d−1).

[Budget](Budget.lean) reduces this identity modulo two. A(V) has the
parity of the number of extensions of V in E. Every nonempty V of
odd parity costs at least one unit of energy. Each even nonzero
maximal coefficient costs at least four units on its own set.
[Partial](Partial.lean) counts 4^d partial transversals, allowing one
empty option in each triple. Each has an odd number of completions in
F. [Distance](Distance.lean) bounds the change when F is replaced by E.
Each added or removed term can change the parity on at most 2^d−1
nonempty subsets.

For the next two residue classes use p = 2 or p = 4. Suppose the top
coefficients are p modulo 2p on F and zero modulo 2p elsewhere. Then
all A(V) are even. The top terms alone use at least 3^d p² units of
energy, leaving at most B = 4^(d−1) − 3^d p² for smaller nonempty sets.

For a partial transversal V put m = d−|V| and let U_j(V) be the sum
of A on supersets formed by adding j labels. [Layers](Layers.lean)
shows that a coefficient b(T) contributes with multiplicity
choose(|T|−|V|,j) when T contains V. [Leading](Leading.lean) and
[Residues](Residues.lean) interpolate the top layer. For p = 2 and
m > 1,

    (1−m) U_0(V) + U_1(V) = 2 mod 4.

For p = 4 and m > 2,

    choose(m−1,2) U_0(V) + (2−m) U_1(V) + U_2(V) = 4 mod 8.

The weights cancel contributions from the preceding one or two
layers. All lower terms vanish modulo the stated modulus, and the full
transversals contribute p times an odd completion count.

Let C_s count nonempty partial transversals with more than s positions
missing. [Core](Core.lean) bounds C_s from below by counting full
transversals and their faces. [Charge](Charge.lean) applies each
congruence to those C_s sets. For the first, the two layers together
use at least four units. For the second, count the first two layers
twice and the third once. Every nonzero even coefficient costs at
least four, and if the first two sums vanish the third sum has
absolute value at least four. Its energy is at least eight since
z² ≥ 2|z| for even integers z. A set of size below d can be above at
most choose(d−1,j) of the sets counted at distance j. Consequently

    4 C_1 ≤ d B                    for p = 2,
    8 C_2 ≤ (2d + choose(d−1,2)) B for p = 4.

[Numeric](Numeric.lean) checks the resulting finite integer inequalities.
[Fifteen](Fifteen.lean) finishes by observing that any positive common
normalized magnitude must be below five through d = 15, by the top
energy alone. Odd magnitudes are excluded by parity, and the two even
possibilities are covered by the congruences above. The proof leaves
open larger degrees with additional residue patterns.
