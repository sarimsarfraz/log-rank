# Solvable groups at large Fourier weight

The entry point `LogRank.Solvable.High` proves the descent and protocol
**conditional on** `LogRank.Solvable.Inverse`. That hypothesis is a
proposition defined in `InverseSpec.lean`. It quantifies over every
finite solvable group, its unitary Fourier table, a Boolean function
and numerical parameters. There is no extra assumption on an individual
input to the resulting communication protocol.

## Statements

* `Solvable.coset` gives a constant left coset with subgroup index
  measured in bits. `Solvable.protocol` bounds deterministic communication
  for the translation matrix with entries f(xy).
* The same explicit cost bound applies to both results. Writing r for
  the real matrix rank, it is exp(10¹⁵ log(2r)^(3/4)), with natural log.
  The variants `coset_of_rank` and `protocol_of_rank` accept an upper
  bound on the rank.
* `coset_subpower` and `subpower` give a constant C for each positive ε
  uniformly over all finite solvable groups. The proof uses
  C = 2^ε exp(10¹⁵ (10¹⁵/ε)³). The standard Mathlib instance
  `Group.IsNilpotent.to_isSolvable` covers nilpotent groups.

## Accounting for each restriction

Write L = 1 + log(r+1), Λ for Fourier weight, and Φ for the degree
potential, which weights each block by one plus the base-two logarithm
of its degree. Then 1 ≤ Λ ≤ Φ ≤ 2LΛ and log Φ ≤ 3L. With threshold B ≥ 1,
failure of the test at cost B and discarded mass 1/B permits a subnormal
refinement of log-index at most B(1+2B). This refinement increases the
cost of a step to at most 6B² bits. The translated restriction lowers
2Φ by at least Λ/B. Consequently 4BL log Φ decreases by at least one.

`High.Descent` uses strong induction on the floor of this last real
quantity. The group, table and function can change at each descent.
The initial rank bound remains valid by the submatrix inequality, and
solvability descends to all subgroups. After at most 12BL² steps the
small-weight proof applies. Combining its cost with the restriction
cost gives one constant left coset at cost at most 346 B³ L⁵. Ordinary
rank reduction via `protocol_of_cosets` gives communication at most
1390 B³ L⁶.

## Parameters

Set t = log(2r)^(1/4), d = floor(t/10¹¹), K = exp(2·10¹¹ t³), and
B = K⁵⁰⁰. The inverse estimate applies when d is positive, since
10¹⁵ (10⁹ d)³ ≤ log K and r ≤ K^d. When d vanishes, r ≤ K, so the
Fourier weight bound follows directly from rank. Also 1390 ≤ K and
L ≤ K. Hence the displayed costs are bounded by K¹⁵⁰⁷ ≤ K⁵⁰⁰⁰.
