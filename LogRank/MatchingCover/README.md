# Private affine evaluation on perfect matchings

Import `LogRank.MatchingCover.Application` for all the results below.
They are in `LogRank.MatchingCover`. The matching applications use two
explicit graph results. [TripleBound](../Matching/Spec.lean) bounds
rainbow vertices on a triple of perfect matchings.
[Certificates](Evaluation.lean) says every bounded integer-valued affine
objective on perfect matchings is certified at each matching by at most
3b of its own edges. Both graph inputs are proved and applied in
[Matching.Main](../Matching/Main.lean), which includes zero range.

## Universal evaluation

For a finite loopless multigraph G with edge set E, let d be the
dimension of the real vector space spanned by differences of perfect
matching incidence vectors. Equivalently this is the affine dimension
of the perfect matching polytope. For every positive integer b the
communication bound in bits is

    2904 b² ⌈log₂(2+d)⌉².

[Evaluation](Evaluation.lean) proves `evaluation` with Alice's input
the subtype of perfect matchings. Bob's input `Objective G b` is a
function valued in the integers 0 through b, affine in the edge
indicators on all perfect matchings. Its behavior on other subsets of
edges is irrelevant. `evaluate_maps` allows arbitrary private inputs
from which Alice and Bob determine their own matching and objective.

[Affine](Affine.lean) proves `affine_evaluation` directly for Bob's
input a real affine functional on edge space. It must take values in
0 through b at every perfect matching. The leaf gives the exact real
value. The protocol never transmits a real coefficient. The theorem
permits infinitely many possible private functionals.

The row-span rank r of the incidence matrix satisfies r ≤ d+1 by
adjoining the origin to the points before taking the direction space.
After replacing certificate edges by the representatives below, the
general cover theorem applies with R = 40r⁵ + 2r + 1. The bound
⌈log₂(2+R)⌉ ≤ 7⌈log₂(2+d)⌉ gives at most 22b⌈log₂(2+d)⌉
for the ceiling of the logarithm of two plus the cover size.
The factor 2904 equals 6 · 22².

## Boolean row-hull consequence

[Hull](Hull.lean) defines `HullModel` using two affine maps between
the ambient spaces. They map the convex hulls into one another and are
inverse on the hulls. This permits different ambient dimensions. It
also permits repeated rows. Every point in either generating set is
extreme because each coordinate is an endpoint of its allowed
interval. The inverse maps therefore give a correspondence between
the distinct Boolean rows and perfect matchings. Affine dimension is
bounded by the rank of the signed communication matrix, since each
difference of encoded rows is a scalar multiple of a difference of
signed rows.

[Application](Application.lean) proves `boolean_rows` for zero-one row
patterns, `sign_rows` for signed patterns, and `row_hull` for any two
ordered real labels. For a Boolean function f of real rank r of the sign matrix
the resulting public Boolean protocol has cost at most

    2904 ⌈log₂(2+r)⌉².

Each column pulls back to an affine objective taking values in 0 and 1
on every perfect matching. Applying universal evaluation with b = 1
and decoding that bit proves the result. An arbitrary projection of a
higher-dimensional matching polytope does not supply the two inverse
maps used here.

## Compressing perfect-matching edge predicates

Import `LogRank.MatchingCover.Compression`. Given the
[triple bound](../Matching/Spec.lean), `LogRank.MatchingCover.compress`
produces at most 50(2+r)⁵ edge names. Every edge occurring in some
perfect matching has a representative on this list with the same
membership predicate on every perfect matching. Here r is the real
dimension of the span of the incidence vectors. The sharper
[Compression.precise](Compression.lean) uses at most 40r⁵ + 2r + 1
names and guarantees every chosen edge is usable.

1. [Row and column bases](CompressionBasis.lean) of the incidence
   matrix have complementary roles. The r basis matchings cover all
   usable edges. The r basis edge tests distinguish every pair of
   perfect matchings.
2. [CompressionHigh](CompressionHigh.lean) counts vertices incident to
   at least three usable edges. Each such vertex sees three different
   edges on a triple of basis matchings. The assumed triple bound gives
   at most 20r⁴ vertices. Each is incident to at most r usable edges.
3. [CompressionClass](CompressionClass.lean) groups equal and
   complementary predicates. If a class avoids every high incidence,
   any vertex it touches has all its usable edges in that class. Take
   this class from one perfect matching and everything else from a
   second. The result is perfect. If the class also avoids the column
   basis, the result must equal the second matching, so the predicate
   is constant.
4. Each usable predicate therefore equals a high incidence or basis
   test, a complement of one of those, or the constant one. Keep one
   actual usable edge for each realized name. The construction also
   handles an empty family of perfect matchings and parallel edges.

The compression argument has no graph-connectivity requirement. It
uses no perfect-matching polytope theorem. Its only graph-theoretic
premise is explicit in the theorem statement.

## From positive certificates to public outputs

Import `LogRank.MatchingCover.Main`. The two theorems in
`LogRank.MatchingCover` prove the general communication step of
`lower/matching-evaluation.md`, section 3. Their inputs may be any two
finite types. Communication counts binary protocol steps, and each
leaf publicly identifies the output.

* [cover](Play.lean) takes a family of K or fewer monochromatic
  rectangles covering every input pair. It gives a
  [ValueProtocol](../RangeSpec.lean) of cost at most
  6⌈log₂(2+K)⌉² for any nonempty output type. Labels need no encoding.
* [certified](Main.lean) takes a function with values from 0 through b
  and a public list of at most R Boolean row predicates. At each pair,
  at most m predicates true at this row must force the same answer on
  all rows satisfying them in this column. Their choice can depend on
  both inputs. The resulting protocol costs at most
  6⌈log₂(2+(R+1)ᵐ(b+1))⌉² bits.

For the second theorem, pair each possible short list of predicates
with each possible output. The rectangle uses the rows satisfying
the list and the columns giving that output on every such row.
This produces at most (R+1)ᵐ · (b+1) rectangles.

[Cover](Cover.lean) proves that reporting can stop when both sides
fail. A projection is reportable if it meets at most three quarters
of the remaining projections on that side. If neither party can
report, each rectangle containing the actual input meets more than
half of the family on both projections simultaneously. Any two such
rectangles therefore have a common rectangle meeting both, so the
colors agree. A report only needs to specify one rectangle index.
[Play](Play.lean) implements the protocol by induction on the number
of remaining rounds. The proof keeps the original rectangles even
when the current public input domain shrinks.
