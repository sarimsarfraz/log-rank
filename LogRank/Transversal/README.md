# A transversal obstruction for Boolean polynomial coefficients

[Spec](Spec.lean) states the test, [Obstruction](Obstruction.lean)
proves `LogRank.Transversal.obstruction`. The variables are bits and the
coefficient of a finite set U is that of the product of the variables
in U. Evaluation at the input with ones in Z is the sum over U ⊆ Z.

Take d positive and d disjoint triples of variables. Suppose every
nonzero monomial supported in their union has degree at most d and
the only nonzero degree-d monomials there are transversals, using one
label of each triple. Then a two-valued function on this subcube cannot
have **every** transversal nonzero with coefficient sign determined by
a constant, unary terms and pairwise terms added modulo two. The
magnitudes may vary arbitrarily. Both 0,1 and −1,1 outputs are covered.
The theorem leaves general signs and other degree-d terms open.

## Parity argument

[Parity](Parity.lean) proves a general block form of the counting
argument. Over the two-element field, let x consist of blocks of b
bits each, b positive. Assume Qᵢ has degree at most b, vanishes when
block i is zero, and the sum of the Qᵢ vanishes pointwise. Then an odd
number of points with every block nonzero satisfy all Qᵢ = 0.

Let δᵢ be the degree-b indicator of a zero block. Expand the product of
1 − Qᵢ + δᵢ over all blocks. It detects exactly the desired points.
Every summand except the product of all δᵢ has some factor 1 − Qⱼ.
This factor can be removed without changing any value. Indeed when
the remaining factors are nonzero, every other Qᵢ is zero, forcing
Qⱼ = 0. The degree drops below the total number of bits. The
Chevalley–Warning polynomial sum lemma gives zero. Only the product of
all δᵢ contributes, and it sums to one.

[Interactions](Interactions.lean) takes b = 2. A nonzero block (s,t)
selects a pair from a triple by incidence vector (s,t,s+t). A quadratic
polynomial records the sum of all incident mixed second differences.
[Box](Box.lean) uses the parity result to select a pair in every triple
so that all products of opposite coefficients have the same sign.
[Difference](Difference.lean) extracts the full alternating difference
of the squared function on this box. It must vanish for any two real
output values, contradicting the common sign.
