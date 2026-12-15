# Rank elimination by certifying row traces

[Spec](Spec.lean) states the public dictionary hypothesis and the
decision-list corollary. [Eliminate](Eliminate.lean) proves
`LogRank.Trace.elimination`. [Lists](Lists.lean) proves
`LogRank.Trace.decision_lists`. Both use `Ordered.BobOn` from
[OrderedSpec](../OrderedSpec.lean). The two parties exchange bits and
Bob computes the real output locally.

## Dictionary hypothesis

The matrix has rank at most `2^d`. On every nonempty subset of the
allowed rows, provide a common dictionary of at most `2^n` row subsets.
Every column has a function from a fixed space V of dimension at most
`2^l` which is nonzero somewhere on these rows. Each row where it is
nonzero belongs to some dictionary set on which the column is constant.
The function, the certifying sets and the constant values can vary
with the column. There is no condition on the other rows and V need not
contain the constant functions.

## Proof and costs

[Rank](Rank.lean) uses the rank of all pairwise row differences. It
starts at most at the rank of the given matrix and vanishes exactly
when Bob can compute the answer without communication. A certifying
trace gives a zero corner of this difference matrix. The two strip
ranks add up to at most the current rank by Sylvester's inequality.

[Stage](Stage.lean) starts at rank strictly below `2k`. A high trace
has rank at least k with all current columns. If every column is
certified by some high trace, send the trace name. The corresponding
columns have rank below k on **all rows of the stage**. This remains
true even for rows set aside earlier by the public computation.
Otherwise choose a column without any high certifying trace. Its
witness is supported on a union of at most `2^n` low traces. Continue
on the zero set of this witness. The subspace of V vanishing on the
surviving rows strictly increases in dimension. Thus after at most
`2^l` removals the low traces suffice to cover all rows, unless a
column cover has already been found.

Only one speaker is needed per stage. The existence proof chooses
either a row cover costing at most `n+l` bits or a column cover costing
at most n bits. [Eliminate](Eliminate.lean) gives the stronger explicit
bound `(d+1)(l+n)` for all d, including zero.

For a private decision list, the first satisfied predicate in its
order determines the output. On a set of rows, the first predicate
with any satisfying row certifies its entire trace. Add the universal
predicate to handle a private default answer. The span of the predicate
indicators supplies V. There is no length restriction or consistency
requirement on the orders.
