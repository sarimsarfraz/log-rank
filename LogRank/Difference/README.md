# A rank bound for conjugacy classes of differences

Choose finite subsets X and T of a group S. Assume 1 ∉ T and that for
every distinct x,y in X, the difference x⁻¹y is conjugate in S to an
element of T. Neither X nor T has to be a subgroup. Representatives
may be repeated up to conjugacy.

[Count](Count.lean) proves |X| ≤ (d² + 1)^|T| for any faithful complex
unitary representation U of degree d. Indeed, the table with entries
tr(U(x)⁻¹U(y)) is a sum of d² outer products. The diagonal takes the
value d. All off-diagonal values lie in the image of T under the
character, which omits d by unitarity and faithfulness. Apply one
normalized linear factor entrywise for each distinct value on T.
The resulting matrix is the identity on X. Its rank is at most
(d² + 1)^|T| by [entrywise interpolation](../TwoThirds/Interpolation.lean).

[Degree](Degree.lean) takes logs when both sets are nonempty. The test

    log |S| · |T|² ≤ 250000 · log² |X|

then gives log |S| ≤ 10⁶ log²(2d). This supplies the hypothesis of
the [protocol theorem](../Degree/README.md). See the exact
[quantifiers](../DifferenceSpec.lean). An assertion that every
nonabelian finite simple group is alternating or has such sets
remains an explicit hypothesis of `finite_group_of_differences`.
