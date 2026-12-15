# The solvable inverse estimate

The main theorem [restriction](Inverse.lean) uses an integer d ≥ 1,
D = 10⁹ d, K ≥ 1 and log K ≥ 10¹⁵ D³. Suppose the full real sign rank
is at most K^d. For each subgroup of natural log index at most K^500,
suppose one can retain all but K^(-500) of the normalized Fourier
weight on inequivalent irreducible restrictions. Then the original
Fourier weight Λ is strictly less than exp(17 D²), hence at most K.

## One common polynomial

[Blocks](Blocks.lean) normalizes the coefficient functions of the
active irreducibles and gives them probabilities proportional to
their weights. [Cancel](Cancel.lean) uses f² = 1 to bound the sum of
the sizes of the blocks indexed by pair totals. The upper bound is
Λ⁻² plus the failure probability of a reducible pair. This last term
is needed because the absorbing element records no representation.

[Model](Model.lean) samples an input row X and uses the output law
conditioned on the same total. A label gives one squarefree monomial
in the strong input positions. Its coefficient includes the posterior
probability, an independent group translation, and a common finite
random sign test in the input tensor factors. Labels with the same
monomial are added before taking norms.

The functions in [MonoidTest](../MonoidTest/Coeff.lean) represent
Fourier matrices by their coefficient functions. Multiplying by a
character inserts an identity factor. [Duplication](../MonoidRows/Duplication.lean)
makes each output block supported on its strong positions except for
controlled errors. Real random signs suffice for the needed second and
fourth moments. [Lower](Lower.lean) uses orthogonality, the list bound
and the squarefree polynomial inequality. The expected coefficient
norm of the square is at least exp(−32 D²).

## The upper comparison

[Dual](Dual.lean) assigns the conjugate phase to each realized
coefficient. This turns its absolute value into a real linear
functional of the summands, allowing a posterior replacement with
cost bounded by the distance of the two label laws. [Remainder](Remainder.lean)
retains the other output letters and sums the two labels by their
common total. [Functional](Functional.lean) defines a single test per
total with norm at most one. [Replace](Replace.lean) proves exact
agreement when the supports are usable and disjoint. The possible
error from each exception is at most two. [Upper](Upper.lean) obtains
an upper bound of Λ⁻² + K^(-400) + 7 exp(−40 D²) after cancellation.
The two bounds yield the stated numerical comparison.
