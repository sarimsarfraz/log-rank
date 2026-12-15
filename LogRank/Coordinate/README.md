# Adaptive observations and dimensions

[Reads](Reads.lean) is a query tree on a group. At each step a homomorphism
with target size at most M is chosen as a function of the past answers.
The tree observes its exact answer. [Range](Range.lean) shows that a
function constant on the fibers of a recorded answer can be computed
at the same cost.

If the number of queries is at most d, [Observe](Observe.lean) provides one
subspace of dimension at most (M²)ᵈ containing all left translates of all
complex functions of the output. At a node the ambient group element
translating the input can change which child is needed for a given
fiber. Keeping one subspace for every pair of child and fiber costs M².

The proof uses [sums of subspaces](Span.lean) and a pullback along the
diagonal homomorphism in [Diagonal](Diagonal.lean). In particular, the
entries of two matrix functions on the same source can be multiplied at
the product of the two dimension budgets. This does not require their
arguments to be independent.
