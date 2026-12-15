# Two symbols with arbitrary real values

[Spec](Spec.lean) states the four tensor-power communication bounds
for an arbitrary injective map from Booleans into the reals. The
ordinary and tensor ranks always refer to the given encoding.
[The main file](../PowersEncoding.lean) proves each bound using
the corresponding theorem for values in {−1, 0, 1}.

## Why the tensor degree causes no additional loss

For an encoding g choose a ternary encoding h with the same zeros.
For each Boolean value c we can write h(c) = a g(c) + b. Choose one
column and partition the rows into two classes according to the value
in that column. On a class where the chosen column is a fixed nonzero
value v, add b/v times that column to each rescaled column. This gives
a linear transformation on row vectors. If v is zero, then b is zero
and the scaling already suffices.

A linear transformation induces a linear transformation of each tensor
power. Summing the ranks on the two row classes gives at most twice the
original rank for every degree. The transpose gives the same bound on
column powers. Switching g and h gives the reverse bounds. This works
on each submatrix independently and includes empty dimensions.

## Transferring the estimates

[Ranks](Ranks.lean) proves these comparisons. [Costs](Costs.lean)
absorbs the factor of two into absolute constants and uses the direct
protocol if the ternary rank is at most one. [Hereditary](Hereditary.lean)
handles the two hypotheses on every sufficiently large submatrix.

* For a power saving ε, retain min(ε/2, 1/2) and raise the rank cutoff.
* For the uniform density at degree m, divide the admissible density
  by 2^(m+1). This preserves its independence from the rank cutoff.

The build target is `lake build LogRank.PowersEncoding`.
