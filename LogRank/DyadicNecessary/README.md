# Necessary failures of negative type

[The main result](Main.lean) applies the three [price estimates](../DyadicApprox/README.md)
to the same regular minimizing law. Write B for the fiber budget.
Assume L ≥ 1000, L ≥ 340 log(2r) and B ≤ L, where r ≥ 2 bounds
the Walsh sparsity. Nonconstancy implies

$$
 \mathrm{priceMass}\ge\frac1{16B},\qquad
 \mathrm{activeMass}\ge\frac1{64B^2},\qquad
 \mathrm{priceLoss}\ge\frac1{16B^2}.
$$

Indeed [the centered moment](../DyadicMoments/Main.lean) gives
1/Z ≤ 1/2, so 1 − 1/Z² ≥ 3/4. The error 28B/L⁴ is at most
1/4. [Subtracting this error](Gap.lean) gives all three bounds.
The first concerns the positive part of the nontrivial Walsh
spectrum of the price. The second and third also depend on the tilt.

At L = 1000 exp(√(672 log(2r))), the theorem
`restricted_obstruction` supplies an affine restriction of
codimension at most L^100139. The same witness gives the
[rectangle conclusions](../DyadicRectangles/README.md) and either
a constant restriction or all three lower bounds. Independently,
[the sparse operator bound](../DyadicGram/README.md) controls
off-diagonal convolution at this scale. None of these inequalities
alone rules out the nonconstant case.
