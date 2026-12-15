# Simultaneous choice of a probability table

A [feasible table](Spec.lean) has two specified, identical marginals,
is symmetric, and has mutual information at most B. It is represented
as a real function so that convex combinations are pointwise.
`toLaw` recovers the probability law in [the statement](../PPTSpec.lean).
The cost extends continuously to zero entries. [Convexity](Convex.lean)
also allows a table to be averaged with its transpose.

For a label score A, [loss](Loss.lean) is its diagonal expectation
minus its expectation under the table. Assume a common family r(z)
of feasible tables on the right edge of the strip. Then
[`choose`](Main.lean) finds **one** feasible table p such that for
every score A with a strip certificate of derivative at least d
for the signed loss at r(z), the loss at p is at most −d.

The proof applies [minimax](../PPTDual/Minimax.lean) to the convex
family of certified continuous functions. The closure of certificates
under addition, nonnegative scaling and constant shifts is essential.
The family can include scores coming from different matrix dimensions.

[The measurement estimate](../PPTMeasure/README.md) bounds the information
of the table of squared block norms of a complex matrix power.
[The block argument](../PPTBlock/Table.lean) identifies conjugation of
the exponent with transposition of the table and proves feasibility
after symmetrization. These lemmas apply to a prescribed family.
Producing a family with the desired error and information parameters
requires a separate construction.
