# Finite tests for a family of rectangular matrices

[Setting.gauge](Gauge.lean) combines [finite regularization](../ScaleTransfer/Spec.lean)
with an operator bound for random signs. Its conclusion has two quantifiers
that are worth distinguishing. On the original law the new gauge can fail
with probability at most exp(−K^(b/2)). Every real input y passing the
gauge satisfies the block bound for every real unit-ball vector t,
even when y has probability zero.

## What is bounded

Write Fₛ for maps from J to I. The vector H(y,t) has coordinates
⟨t,Fₛy⟩ indexed by s. The tests are maps Σₛ zₛFₛ divided by four.
[Setting](Response.lean) records the two dimensions, logarithmic margins,
a bound R on all unit-ball combinations, and bounds on both sums of
squares. The other hypotheses are a scalar tail bound for the field of
inputs and a mean square at most one for every unit-ball combination.
The gauge contains at most exp(K^(9a)) tests. It enforces ‖H(y,t)‖ ≤ 8.

## Finite sign calculation

For symmetric matrices Hₛ and uniform signs ε consider G = Σₛ εₛHₛ.
Assume Σₛ Hₛ² ≤ cI. Flipping a sign replaces G by a matrix G′ with
G − G′ = 2εₛHₛ. The [spectral comparison](../ScaleSigns/Spectral.lean)
uses a basis diagonalizing G on the left and one diagonalizing G′ on the right.
The [scalar inequality](../ScaleSigns/Scalar.lean) controls a divided
difference without dividing by a spectral gap. Hence repeated eigenvalues
cause no problem. [Averaging the exchange](../ScaleSigns/Moment.lean) gives

    E tr(G^(2m)) ≤ d (4mc)^m.

For d ≤ 4^m and m ≥ 1, the [operator estimate](../ScaleSigns/Bound.lean)
uses Q = 16mc. Every squared eigenvalue is at most
Q + tr(G^(2m))/Q^(m−1). The latter expression has mean at most 32mc.
A [symmetric dilation](../ScaleSigns/Rectangular.lean) gives the same
estimate for rectangular matrices with d the sum of the dimensions.

## Selection

The [variance proof](../ScaleSigns/Variance.lean) uses exact orthogonality
of the finite signs. Scalar mixed concentration bounds the variance of
each signed sum by a multiple of its squared operator norm. Averaging gives

    E ‖H − E H‖² ≤ 128mc K^(−a/3).

[Size](Size.lean) bounds this by one at the chosen moment order.
For points with ‖H‖ > 8, the mean after regularization has norm at least
seven. Its direction detects enough points to apply the [greedy cover](../ScaleCuts/Greedy.lean).
The [grid argument](Cover.lean) costs one unit in the detection threshold.

## Pencil comparison

The other use of greedy selection is [the pencil cover](../ScaleCuts/Cover.lean).
[Consequences](../ScaleCuts/Consequences.lean) derives the four statements
in [Pencils](../ScaleCuts/Pencils.lean) from linear transfer. The
[transfer proof](../ScaleTransfer/README.md) supplies that input.
The abstract slice estimate above uses regularization alone.
