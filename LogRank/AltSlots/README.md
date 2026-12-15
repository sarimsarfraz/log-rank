# Two actions on an isotypic summand

The main statements are [fixed_away](Away.lean) and
[Copies.descend_pi](Descent.lean). The first assumes a normalizer estimate
for groups with a prescribed composition profile, a profile for the input
group and a condition on earlier factors of the normal series. The second handles an arbitrary suitable
perfect cover of a product of large alternating groups.

## The irreducible type

Write N for a normal subgroup and ω for an irreducible representation of
N. The inertia group H preserves its character. For a subgroup S of H,
[Fixed](Spec.lean) says that ω(sns⁻¹) = ω(n) for every s in S and n in N.

[Normalization](Normalization.lean) divides an invertible intertwiner by
a root of its determinant. Schur's lemma and positivity of the Gram matrix
make the resulting matrix unitary. [Graph](Graph.lean) then uses the group
of pairs (h,M) where M implements conjugation by h and det(M) raised to
the order of N is 1. This determinant condition includes the original
matrices ω(n). Over the identity of H there are only scalar matrices whose
scalars belong to a finite set of roots of unity. The group is finite.

Write D for the group of implementing matrices and T for the subgroup
coming from pairs over N. The restriction to T is irreducible because
it contains ω(N). Write L for the elements of H implemented by the
identity. [Inheritance](Inheritance.lean) passes the composition
profile from N to T. The group lying over N has a solvable scalar
kernel, and T is a quotient of this group. [Normalizer](Normalizer.lean)
uses the [relative estimate](../RelativeNormalizer/README.md) for D
and T and passes the resulting bound to H/(NL), a quotient of D/T.

[Chain](Chain.lean) and [Protected](Protected.lean) now descend the
earlier factors one by one. Above a small factor every map from S to
the surviving quotient is trivial. Above a protected factor the
conjugation action from S is inner on the surviving quotient. The
[protection hypothesis](../Chief/Factor.lean) forces the implementing
element to be trivial in that quotient. Hence S lies in L.

[Avoid](Avoid.lean) proves that a perfect group mapping onto a product
of large alternating groups with solvable kernel has trivial image in
every group with the prescribed small-section bound. [Away](Away.lean)
checks this for the perfect residual over the unmarked points, using
nilpotence of the kernel of the minimal lift.

## The multiplicity space

[Columns](Columns.lean) and [Copies](Copies.lean) give isometric
intertwiners Jᵢ for the copies of ω inside an arbitrary unitary
representation U. The sum of their range projections equals the
isotypic projection. Under Fixed, [Action](Action.lean) constructs a
unitary representation on the multiplicity space from the scalar blocks
Jᵢ* U(s) Jⱼ. Its restriction to S ∩ N is scalar.

[Descent](Descent.lean) uses the [projective lift](../AltProjective/Lift.lean)
to descend that representation exactly along a surjection from S to
the unmarked alternating factors when S is perfect, the kernel lies
in N and each factor has at least 10 + 40 log b letters, with b the
multiplicity. The resulting matrix identity holds on each Jⱼ.
