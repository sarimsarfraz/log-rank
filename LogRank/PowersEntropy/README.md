# Finite-dimensional entropy and repeated quantum tests

The interfaces are in `Spec` and `ComparisonSpec`. Import `Product` for the
comparison with one independent input per slot and `Split` for the
comparison with one distinguished slot. Both use real finite matrices and
arbitrary finite probability laws. Null events may contain nonunit vectors.
No comparison assumes that the average state is invertible.

## Definitions

`State ι` stores a positive semidefinite real matrix A of trace one.
`State.H` is the negative sum of λ log λ over the eigenvalues with
multiplicity. `State.AC` is inclusion of supports, expressed by testing
null directions of the second state. `State.rel` is the finite trace
formula for relative entropy. The data-processing theorems take `AC`
explicitly. Lean's real logarithm is zero at zero, and the proofs verify
that terms that would need the logarithm at a singular endpoint have
zero weight. `Measurement J ι` stores pairwise orthogonal symmetric
projections summing to identity, indexed by the finite outcome type J.

`Ensemble X ι` consists of a finite law μ and real unit vectors on its
support. The density matrix `e.ρ m` is the mean outer product of the
m-fold tensor powers of one sampled vector. `e.H m` is its entropy.
An isotropic upper bound is stated by testing against every PSD matrix.
`e.Cap C c K` is only the upper tail bound for each quadratic test by a
positive contraction, with argument h > 0 and cost C exp(−c K h²).

## Data processing including singular states

`DPI/Overlap` forms the joint spectral weights aᵢ |uᵢ⋅vⱼ|² for eigenvalues
aᵢ and bⱼ of the two states. In `DPI/Path`, interpolate these eigenvalues
linearly and average the logarithms with these weights. The decrease from
0 to 1 is exactly relative entropy. On the open interval, one minus t
times the derivative is the variational maximum over all real matrices X
of

    2 tr(X A) − (1−t) tr(Xᵀ X A) − t tr(X Xᵀ B).

`DPI/Variational` proves this by completing scalar squares in the two
eigenbases. `DPI/Partial` and `DPI/Measurement` pull the tests back to
the input to compare the maxima. For measurements the classical output
state is diagonal, so deleting the off-diagonal test entries can only
help. The mean value theorem gives `State.rel_dpi` and `Measurement.dpi`.
This argument needs neither an operator integral nor a limiting argument
for singular states.

## Tensor powers and entropy identities

`Tensor/Bundle` allows different pure-state preparations in different
finite dimensions, indexed by one common law. Diagonalizing each factor
and multiplying the eigenbases yields the relative entropy between a
shared and an independent preparation, exactly the difference of their
entropies. `Ensemble.groups_rel` permits any assignment of slots to
input groups, including unused group labels. `diminishing` proves the
decrease of successive entropy increments by discarding the first slot
while isolating the last slot for comparison.

`Support` provides a binary projection onto the support of a state. The
true success probability is one and its trace equals the real matrix
rank. `Ensemble.rank_le` bounds this rank by the dimension of any
subspace containing the vectors of positive mass.

## Repeated tests

`Tests/Repeat` and `Tests/Classical` analyze a string of outcomes on
repeated preparations. A union bound controls the reference string
probability by twice the product of the specified masses qⱼ+ε. These
masses need not sum to one. The common-input string has the correct
single-letter marginals. Classical relative entropy against the product
of those marginals gives the lower bound. `grouped_comparison` combines
it with matrix data processing and the tensor identity.

`Tests/Compress`, `Tests/Joint` and `Tests/Tails` show that testing fixed
slots and averaging over unseen inputs preserve positive contractions.
Induction over the independent inputs then gives the tail bound for
an arbitrary joint test. The two main theorems `product_comparison` and
`split_comparison` use explicit inequalities on the tail parameters
and provide exactly the bounds in `ComparisonSpec`. The corollary
`support_comparison` tests the support projection only. For split tests,
`first_mean` derives the required conditional mean bound from a partial
trace inequality.
