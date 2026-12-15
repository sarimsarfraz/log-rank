# Smooth choices in mixed AND

[Spec](Spec.lean) gives the self-contained statement.
[MixedSampling](../MixedSampling.lean) proves
`LogRank.MixedSampling.obstruction : Obstruction`.

A real polynomial on sets takes the value
`b + ∑_{U ∈ S, U ⊆ Z} c_U` on the input with ones in Z. Assume
`|S| ≤ 2^d`, with `d ≥ 1`. Choose sets from S one at a time.
The available choices may depend on the entire preceding list. At each
step a nonempty pool has natural weights summing to a positive number.
Each pool member u offers a choice `A ⊆ u` from S. Every nonempty
difference of a member of S by a union of at most t members has at
most a `1/M` fraction of the weight in supersets. We use

* `M = 100 d²`
* `t = 10 d M`
* `q = 40 d`.

Under these assumptions it is impossible for every attainable length-t
list to have a polynomial Boolean on the subsets of the list's union
and differing from its value at the empty set on every chosen set.
The coefficients and constant may depend on the final list. The
predicate `Good` permits arbitrary additional information to constrain
which lists are available. Repetitions are allowed.

## Adaptive choices

[Core](Core.lean) starts with all nonempty differences U ∖ A, where
`U ∈ S` and `A ∈ S ∪ {∅}`. In each difference retain a nonempty
part R whose coordinates have occurred exactly g times so far.
If a choice covers R, increment g. Otherwise remove the choice from R.
The current R remains a difference of the permitted kind at each step
where a choice must be made. Sum `2^g` over the initial differences.

[Greedy](Greedy.lean) uses weighted averaging to choose a step that
increases this sum by at most a factor `1 + 1/M`.
[Budget](Budget.lean) bounds the final sum strictly below `2^q`
using `(1 + 1/M)^M ≤ 4`. Thus every initial difference still has
a coordinate of frequency below q. The set Z of coordinates of
frequency at least q activates exactly the same terms as the empty
set, and `Z ∪ A` activates exactly the same terms as A for every
`A ∈ S`. This applies to all the adaptively chosen sets simultaneously.

## Sensitive blocks

[Sensitive](Sensitive.lean) gives a finite list version of the
fractional monotone block sensitivity bound. If every block flips the
Boolean value at a baseline, each coordinate lies in at most q blocks,
and there are at least `4 m q` blocks, then `m ≤ d²`.
Use `A ∖ Z` for the blocks above and `m = d² + 1`.

[Switch](Switch.lean) counts adaptive query paths after sampling m
blocks independently with replacement from the list. For each
monomial, choose an outstanding coordinate and count both responses
to each possible unused switch covering it. A bijection exchanging the
queried switch with an extra sample separates that index from the
remaining recursion. The average number of paths of length n is at
most `2^{-n}`, so one assignment has no paths of length `d+1`
for any monomial.

[Degree](Degree.lean) deduces a bound of d on the degree of the
Bernoulli average as a univariate polynomial. [Bernoulli](Bernoulli.lean)
bounds its derivative at zero by `d²` using Mathlib's Chebyshev
extremal theorem. Flipping each individual switch changes the output,
so the derivative has absolute value m.
