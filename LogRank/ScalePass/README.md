# A schedule uniform in dimension, scale and accuracy

[Main](Main.lean) proves the full [schedule](../ScaleModel/PassSpec.lean).
Its constants are fixed before the maximum grade n, the scale K and the
target error δ are supplied. It uses the unconditional [cut estimates](../ScalePrice/Complete.lean)
and [regularization](../ScaleTransfer/Regularization.lean).

## One pass

A pass starts with current grade n and a fixed word budget m ≥ n.
The [shape](Plan.lean) fixes a polynomial A ≥ 10,000 for the whole
recursion. It dominates 1/α, the constants in the cut estimates, the
inverse rate gap and the largest allowed number of slots. The dimension
exponent is A³ and ξ = A⁻¹⁰⁰. Let U ≥ 1 bound the logarithms of the
width W and of 1/δ **at entry to the pass**.

All [levels](Levels.lean) have the form Lᵢ = Aⁱ U. The arithmetic uses
only one copy of U throughout a pass. Set G = L₂₀₀, X = L₂₀₂,
F = L₂₁₂, H = L₂₄₂ in the [one-step certificate](../ScaleStep/README.md).
For i = n − k steps already completed, the [tiers](Tiers.lean) have
these logarithms.

| Quantity | Logarithm |
| --- | --- |
| Bound on values | (i + 1) A⁶ |
| Coefficient cap | (50i + 1) G |
| Slope | 200 X (i + 1) (1 + 3/n)ⁱ |
| Width | 4 U + 30 X i |

The factor (1 + 3/n)ⁱ is at most exp(3) for i ≤ n. The [loss estimate](Loss.lean)
uses ξF = L₁₁₂. [Steps](Steps.lean) gives all the parameters of both
compressions at every k. [Cost](Cost.lean) pays for all later changes
of law on the same decreasing sequence of likelihood exponents.

## Across passes

[Terminal pruning](Trim.lean) uses tolerances exp(−L₂₂₂) and
exp(−L₂₃₀). The next width and reciprocal accuracy both equal exp(L₂₅₀).
[Ready](Ready.lean) verifies all terminal and intermediate conditions
simultaneously. At grades 9 through 20 the [base case](Small.lean)
requires only one regularization.

Each pass lowers n to ⌊(n + 2)/2⌋. The invariant n ≤ 2ⁱ + 2 passes to
i − 1. [Recursion](Recursion.lean) budgets 300 extra powers of A for
each such pass. With i logarithmic in the initial n, the total
[price](Price.lean) is at most exp(C log²(2+n)) times
(2 + log(2/δ))^C. The [multi-field version](../ScaleCommon/README.md)
keeps the dependence on the number of fields logarithmic as well.

