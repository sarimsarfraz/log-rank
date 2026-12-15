# Transferring improved bounds to intervals and boxes

Import `LogRank.Flat.Faster` for the stronger corollaries. The modules
`Budget` and `Rectangular` need only an `AdditionBudget B`, a uniform
nondecreasing nonnegative bound for finite abelian sign addition matrices.
`box_budget` and `square_budget` transfer it with the same endpoint costs.

`hankel_budget` and `toeplitz_budget` hold on any `Fin n × Fin m`, including
empty sides, with cost bounded by `100 log(2r) + B(r)`. When the shorter
side is below the threshold for the extension theorem, one player sends
that index and the other sends the answer. Reversing the column order
converts a rectangular Toeplitz problem to a Hankel problem.

`rectangular_hankel_stretched` and `rectangular_toeplitz_stretched` are
unconditional. The four transfers named `*_of_two_thirds` take the
single hypothesis `SolvableTwoThirds`, specialized via the multiplicative
copy of an additive abelian group. They preserve the term `twoThirdsCost r`.
