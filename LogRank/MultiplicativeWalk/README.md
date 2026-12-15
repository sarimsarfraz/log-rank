# Multiplicative paths and adaptive rank reduction

Import `LogRank.MultiplicativeWalk`. All results are in
`LogRank.MultiplicativeWalk`. A Boolean entry stands for its real sign,
with true represented by one. Costs count individual bits of a deterministic
protocol that determines the answer for both players.

## Statements

* [Spec](Spec.lean) defines `Paths`. A column starts at its sign vector
  and ends at either constant sign. At each step it multiplies by
  one of R public sign vectors chosen privately by the column holder.
  Each prefix must belong to a single public real space W of dimension
  at most d, even after omitting fewer than h factors. Steps carry their
  positions, so repeated choices are permitted. Path lengths can be
  arbitrary. The formal generator sequence is padded to a function on
  the natural numbers, which presumes a nonempty generator type if
  any columns occur. The adaptive results also allow zero generators.
* [AdaptiveSpec](AdaptiveSpec.lean) gives a weaker condition. Before
  each choice an adversary may further shrink the current rows.
  If the column remains nonconstant, the column holder can name a
  generator nonconstant there. The continuation runs in a space whose
  restriction and product with that generator both fit the old space.
  The answer column itself must fit throughout. `Defend.step` proves that
  one can take the full intersection on the surviving rows.
* [ApplicationsSpec](ApplicationsSpec.lean) covers separation,
  polynomial spaces, and connected families of points of a binary cube.
* [EquivalenceSpec](EquivalenceSpec.lean) formulates a converse and
  the path conjecture equivalent to the unrestricted log-rank conjecture.
* [TraceSpec](TraceSpec.lean) gives a further generalization for one
  rank reduction, using arbitrary trace sets in place of sign levels.

## Protocol bounds

Write b = ceil(log₂(R+1)). For 1 ≤ d,h and 0 < δ ≤ 1/4, a protocol
for every sign matrix of rank at most (2δ)^h d with cost B gives cost

    B + 1 + (ceil(log(2d)/δ) + h) (2b+1).

Here log without a subscript is natural. The theorems `reduction` and
`adaptive_reduction` in [Reduce](Reduce.lean) prove this formula.
With h = ceil(log₂(2d)), [Log](Log.lean) gives `log_bound` and
`adaptive_log_bound` of 1 + 5h(2b+1) bits directly. For arbitrary h,
[Main](Main.lean) supplies `root_bound` and `adaptive_root_bound` of

    O((h+1) d^(1/(3+h)) log^7(2d) log(2+R)).

[Root](Root.lean) derives that exponent by taking
δ = 1/(4 d^(1/(3+h))) and applying the verified Song–Zhang
cube-root theorem to the surviving matrix. Rank zero and empty
domains are included.

## Why the reduction works

[Space](Space.lean) represents restriction by masking off rows outside
the current set. The split space is the sum of two kernels, one per
level of a generator. On current rows its elements are precisely
the functions fitting the old space both before and after multiplying
by that generator. The two halves are the sum and difference divided
by two. If both restricted dimensions exceed (1−δ) times the old
dimension, the sum of kernel dimensions is at most 2δ times the old
dimension.

[Walk](Walk.lean) follows a path until the first generator nonconstant
on the current rows. Skipped factors only change an overall scalar.
Two omission tests, with and without this position, give the new
witnesses after the split. [Adaptive](Adaptive.lean) proves
`Paths.adaptive`. As long as the last generator remains nonconstant
it can be named again, since the split is invariant under its action.
If it becomes constant after a restriction, the residual path initiates
the next move. This proof keeps the actual answer column unchanged.

[Prune](Prune.lean) uses a threshold fixed for one stage and removes
one low level at a time. Its generator becomes constant on the remaining
rows. At most R deletions suffice. Alice indicates her deletion or her
survival. After survival Bob can send a constant answer or the name
of a generator that yields a split. [Exchange](Exchange.lean) constructs
the binary protocols. [Reduce](Reduce.lean) counts low-side restrictions
and split moves separately and recurses on their combined remaining budget.

## Applications and converse

[One](One.lean) gives `one_step_bound` when each column is determined
by the generators whose products with it lie in W.
[Connected](Connected.lean) gives `connected_bound` for binary inner
products. The column labels can be a subset of a connected family in
the Cayley graph of the given generators. The rank d is measured on
the full family. Translating the root of the graph to zero amounts to
multiplying by one row sign, and the bound includes one bit for the
correction. The fourth-root estimate also holds if there are no edges
and the family consists of a single point.

[Polynomial](Polynomial.lean) proves `polynomial_bound` for affine sign
columns using the dimension of the degree-(h+1) polynomial space on
the public row coordinates. More generally, `adaptive_polynomial`
handles degree t by using degree h+t. No independence of coordinates
is required.

[Converse](Converse.lean) proves `converse`. A cost-c protocol has
at most 2^c disjoint accepting rectangles. A path flips their row
predicates whenever the current column belongs to the corresponding
column predicate. At most one such flip affects a particular input.
Every omitted-prefix state lies in the span of the row indicators
and the constant. Both dimension and generator count are at most
2^c+1 for every omission depth simultaneously. [Equivalence](Equivalence.lean)
combines this with `log_bound` for `sign_iff_paths`. Producing
quasipolynomial-size paths of the required depth for arbitrary matrices
is the remaining conjectural assertion.

## Arbitrary traces

Theorems `Traces.adaptive_bound` and `Traces.fixed_bound` use a
decomposition into k functions fitting W, each vanishing on its own
trace on the current rows. Constant columns can terminate immediately.
A public dictionary of at most N traces can change with the rows. When
high-trace decompositions fail, a low-trace cover must contain the
nonempty support on those rows of a function in a fixed auxiliary space
of dimension at most L. The formal hypothesis also requires the original
decompositions before filtering by dimension.

[TraceRank](TraceRank.lean) bounds the rank of columns with the same
named high traces by kδd using a linear map out of a product of kernels.
[TraceStage](TraceStage.lean) uses `LogRank.Trace.progress` to show
that each public deletion spends one auxiliary dimension. With B bits
at terminal rank kδd, [TraceProtocol](TraceProtocol.lean) gives

    B + 1 + ceil(log₂(N^k + 1)) + ceil(log(2d)/δ) ceil(log₂(LN + 1)).

[Traces](Traces.lean) uses the span of the dictionary indicators to
obtain L = N for a fixed dictionary. Its `Traces.Masks.fixed` lemma
allows a private sign mask chosen separately for each column and row
set when the masked sign is locally representable and each level
contains a nonempty dictionary trace.
