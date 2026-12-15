# Rank from a fractional cover by rectangles

For a matrix M over an arbitrary field, suppose that a random rectangle
of rank at most r covers each entry with probability at least δ. For
1 ≤ r and 0 < δ ≤ 1 the public theorem
`LogRank.Fractional.rank_bound_weights` in `LogRank.Fractional.Rank`
proves

    log(2 + rank M) ≤ 48 δ⁻² log(2r/δ).

Its statement uses only the matrix, finite sets, weights and ordinary
sums. The equivalent interfaces `rank_bound` and `rank_polynomial` use
the project's type of finite laws. Only positive-weight rectangles
must satisfy the rank condition. The dimensions, field and signs of
entries are unrestricted. The logarithms are natural.

## A column-dependent test length

Set u = 1/δ and L = log(2ru). Sample t = ceil(32u²L) rectangles. Rows
with the same membership pattern P see the same union of columns
from rectangles in P. On these columns their rank is at most rt.
There are at most 2ᵗ patterns.

For an independent sample of n rectangles, take the union of their
rows and the intersection of their columns. On this rectangle choose
a column basis of size at most rn. The choice does not use the first
sample. For each fixed row x the probability that its pattern misses
any test column is at most rn(1−δ)ᵗ, averaged over both samples.

Test every length n through Q = ceil(12uL). Except with probability
at most one half over the first sample, the probability of missing a
test column is less than η = exp(−u(12L+1))/2 at every length for x.
The property depends on x only through P.

To extend a given row relation to column y, write p for the probability
that one rectangle contains y on the column side. Choose

    n = ceil(12puL).

All n rectangles contain y with probability pⁿ ≥ 2η, using p log p ≥ −1.
The probability they all contain y while missing one prescribed row is
at most (p−δ)ⁿ. Relative to pⁿ, the cost of missing any of the at most
rt+1 rows in the relation is at most

    (rt+1)(1−δ/p)ⁿ ≤ 1/2.

A test therefore exists whose row union contains all these rows, whose
column intersection contains y, and whose selected columns are visible.
The same row coefficients extend to y by expanding it in the selected
column basis. Choosing n according to p removes a factor log(2/δ) from
the draft's bound.

## The final rank inequality

Take a basis of the full matrix's rows. For each initial sample,
the full rank is bounded by 2ᵗrt plus the number of basis rows in
patterns whose rank exceeds rt. Each basis row is in such a pattern
with probability at most one half. Taking expectations gives
rank M ≤ 2·2ᵗrt. This argument works directly for a rectangular matrix,
including rank zero. The final numerical bound follows in `Size.lean`.

## Restricting products to the initial domains

In `Products.lean`, every representation of a product xy as ab gives
one shift g = a⁻¹x. The shifted submatrix still has rank at most r.
The theorem `product_rank_on` permits an arbitrary set of shifts and
arbitrary maps of the input types, with an explicit check that the
shifts from representations all belong to that set. In particular
`product_rank` specializes this to all products of the ambient group.

In `Protocol.lean`, if every group element has at least δ|G|
representations from A × B, `full_popular_solvable` transfers the
solvable protocol bound using the sign rank on A × B. Its exponent
is 3/4. The generic transfer `full_popular_protocol` allows any
exponent and constant from a full-group protocol. The variant
`full_popular_twoThirds` takes the stronger inverse statement explicitly.

## Popularity only on realized products

The two domain theorems assume A and B are nonempty. The function
f on G can take arbitrary values outside AB. Write r for the ordinary
real rank of the sign matrix on A × B.

* `LogRank.Fractional.dense_rank_polynomial` in `Fractional.Dense` works
  for every finite group. When each realized product has at least
  δ|G| representations, it gives a total sign extension with full
  translation rank R satisfying 2R ≤ (2r/δ)^(10⁹ δ⁻⁸).
* `LogRank.Fractional.sparse_popular` in `Fractional.Sparse` works
  for every finite solvable group. The hypothesis is now at least
  δ max(|A|, |B|) representations per realized product. It proves

      D ≤ exp(10²¹ δ⁻⁴ log(2/δ) log(2r)^(2/3)).

  The sharper two-term version `sparse_two_thirds` gives

      D ≤ exp(10⁶ δ⁻⁴ log(2/δ)) log(2r)
          + exp(10¹⁷ (500 δ⁻⁴ log(2r/δ))^(2/3)).

* The underlying `sparse_transfer` is a reduction valid in every
  finite group. It takes an explicit protocol estimate for the finite
  groups embedding into the ambient group. The solvable theorem
  discharges that assumption with `LogRank.solvable_two_thirds`.

### Main ingredients

1. `Completion` fills a partial translation matrix by choosing a
   maximal specified minor and gluing row predictions. Agreement of
   overlapping rows follows from a column-basis bound on the support
   of differences of translates. A single simultaneous translation
   of a full-rank minor bounds the global rank. Over every field the
   condition 36k · #holes ≤ |G| suffices for rank at most 2k given
   local rank at most k. For sign completion we impose the stronger
   condition 100(k+1)² · #holes ≤ |G| and show the entrywise square
   minus one has too small a support to be nonzero.
2. `Margin` proves an elementary decomposition. Choose one side
   of each unstable split according to a running vector, updating
   the vector to reduce its squared distance from every remaining
   point. Approximate the resulting means with tuples, counted
   using an exact finite variance identity. The period subgroup of
   the majority profile has bounded index. Splitting into g K x with
   a single common right shift x gives the same increase in energy
   on every child. All group arguments work without normality.
3. `Domain.Shifts` uses one hypothesis about shifts to derive both
   local rank and local density. For density, fix a realized product z
   in the current frame. Each first input x supplies one shift per
   representation of z. With a shift fixed, the visible first inputs
   inject into the specified products by multiplying them by one
   visible second input. Double counting gives the density estimate.
4. `Matching` handles low-rank errors supported on a union of matching
   relations. Only a relation index, a column-basis index, and a bit
   from Bob are sent per trial. Alphabets can vary by relation and
   are unrestricted in size.
5. `Sparse` first proves a bounded coset cover using the margin
   profile inside B and the elementary bound on |B⁻¹B|. At each stage
   navigate to a single margin leaf, then either resolve a proper
   intersection of small index or fill that leaf and correct the
   low-rank errors. Restricting to the leaf before correcting errors
   avoids the need to assemble a global approximation for the sparse
   protocol. Starting in the ambient group also removes the need to
   exchange initial coset labels. Each recursive call strictly reduces
   the number of unresolved intersections. Only one full-group
   protocol is used along a branch.
