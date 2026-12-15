# From the grouping estimate to the inverse conclusions

[The reduction](Main.lean) takes the [fixed-anchor grouping estimate](../TangentArity/Grouping.lean).
It returns the two product conclusions with common constants. The
[outer implication](../TangentRun/Grouping.lean) gives the communication
and rectangle bounds from the same hypothesis. [Grouped](../TangentArity/Grouped.lean)
proves that hypothesis, and [Main](../TangentArity/Main.lean) applies
the reduction.

## On the right edge

[Phase](Phase.lean) and [Expansion](Expansion.lean) express the vector
after both rotations as a sum indexed by a likelihood level and a
Boolean outcome. At real part one, the false branch has a unit
complex coefficient after absorbing the likelihood into the real
matrix. The true branch has coefficient of modulus 1/Sᵖ. This
[attenuation](Weight.lean) and the norm at level zero give
the short-vector bound on the two cases outside the hypothesis.

[Tests](Tests.lean) proves that contracting any subset of slots of a
short vector against a ball vector in the other slots costs at most
the original Euclidean norm. [Add](Add.lean) proves the linearity
needed to bound the sums. [Channels](Channels.lean) combines all
levels, including the zero level. The total bound is
2·10⁴ √S Z³, with an extra factor S¹⁰⁰⁰ per free slot.

[Samples](Samples.lean) and [Typical](Typical.lean) use separate
independent labels for the mark and the anchor. A union bound over
the levels of a fixed anchor precedes averaging over the anchors.
[The projection](../TangentSym/Main.lean) fixes the vector of copies
on the original label. On independent labels [Fine](Fine.lean)
uses the symmetric tensor estimate, and [Tail](Tail.lean) checks
that the exceptional contribution to the moment is at most one.
[Moment](Moment.lean) gives the estimate on the whole right edge.

## The contradiction

[First](First.lean) recovers scalar concentration for the original
signal from the single-copy premise by an injection of coordinates.
[Right](Right.lean) applies the analytic insertion with the identity
as the inner matrix and the projection as the outer one.
[Inverse](Inverse.lean) compares the initial entropy deficit with
the last single increment. Under failure of the product alternative,
the [schedule](../TangentChoice/README.md) supplies the inputs to
the analytic estimate at a step where the deficit recurrence must fail.
The contradiction gives the first inverse conclusion. Small-factor
selection and monotonicity then give the second.
