# One alternating layer

Let p map a finite group T onto a product of alternating groups on m
letters. [Product](Product.lean) supplies a map a from a finite abelian
group Γ into T such that p following a is onto. The same a is used for
all representations. There is no assumption that p splits.

## Following marked letters

For marks Sᵢ, let K be their pointwise stabilizer and let A be the
largest perfect subgroup of its full preimage. [Track](Track.lean)
queries coordinates of z in Γ to determine a representative d(z) with
d(z)⁻¹a(z) in A. It needs at most 8 ⌈log₂ m⌉ times the total number of
marks. Each answer has at most 8! possibilities.

[Switch](Switch.lean) lifts a group of even permutations on five to
eight letters through the perfect subgroup of its preimage. It uses an
arbitrary enumeration by a cyclic group. If no marked letter is touched,
the representative can be the identity. The [fixed network](../PermutationNetwork/README.md)
and [stage proof](Stage.lean) let us compose these choices. In a product
the marks for the left factor are transported by the observed right
factor. [Away](Away.lean) proves the needed conjugation and multiplication
rules for the perfect subgroups.

## Paying by the degree ratio

For a lower type of inertia index e, [Selection](Selection.lean)
chooses marks satisfying ∑ |Sᵢ| log m ≤ 2 log e. The resulting perfect
subgroup lies inside the inertia group. Under the [protection and
normalizer conditions](../AltSlots/README.md), its action is invisible
on the lower type. If that type occurs with multiplicity b, the remaining
action descends to an ordinary representation on b dimensions.

[Width](Width.lean) uses [marked tuples](../AltTuple/README.md)
to expand this action into at most b² terms. Each term can be read
after observing extra marks of total weight at most 40 log b.
The [coordinate calculation](../Coordinate/README.md) includes
all translates and all matrix entries in a common space.

[Rectangular](Rectangular.lean) applies this bound to the product
of a representation matrix with one isometric embedding of the lower
type. The result costs at most (eb)^40962 dimensions. In an irreducible
upper action, eb is the ratio of the upper and lower degrees.
[Layer](Layer.lean) proves the bound simultaneously for every
constituent and choice of embedding under the cutoff condition.
[The iteration](../Layers/README.md) uses this exact ratio.
