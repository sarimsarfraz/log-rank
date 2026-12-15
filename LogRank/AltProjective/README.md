# Projective actions of large alternating groups

[Lift](Lift.lean) treats a finite group mapping onto one or several
alternating groups. The kernel acts by scalars in a unitary representation
of degree d. If each factor acts on at least 10 + 40 log d letters, the
action lifts to an ordinary unitary representation of the quotient whose
pullback agrees up to scalars. The agreement is exact on the commutator
subgroup. In particular, a perfect cover has exact descent.

## Local obstruction

[Graph](Graph.lean) takes the image of the joint homomorphism to the
quotient and the matrix group. Its kernel over the quotient is central
and represented faithfully. For a perfect subgroup H of the quotient,
[Central](Central.lean) takes the derived subgroup D of its preimage.
This D is perfect, maps onto H, and commutes with the corresponding
subgroup for any commuting factor. When D meets the kernel trivially,
it defines a canonical lift compatible with smaller perfect subgroups.

For disjoint ten-letter sets the corresponding groups D commute.
A nontrivial kernel element in D acts as a nonidentity scalar on
every irreducible constituent of the restriction to their product.
At most 4 log d of these sets can fail to split, by
[Detection](Detection.lean) and the [support bound](../Sections/Support.lean).
Among more than 4 log d sets there is one with trivial obstruction.
[Conjugation](Conjugate.lean) gives the same conclusion for all ten-letter sets.

## Patching

[Patch](Patch.lean) uses induction on the number of letters. Fix one letter
a and five other auxiliary letters. Choose a lift R(x) of a permutation
sending a to x and supported on these six letters and x. Combine it with
the splitting on the stabilizer of a to get a lift on the whole group.

For a three-cycle g the correction from R(x) to R(gx) is supported on
at most ten letters. Both computations agree because the local lift is
canonical. Thus each three-cycle acts by left translation on the chosen
lifts, and three-cycles generate the alternating group. Normalizing the
lift at the identity gives a homomorphism. This argument needs no
presentation of the symmetric or alternating group.

[Product](Product.lean) combines factor lifts. Their images commute
because they lie in the corresponding derived subgroups.
[Realization](Realization.lean) proves exact agreement on commutators.
