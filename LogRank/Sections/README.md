# Finite groups with controlled simple sections

[Basic](Basic.lean) defines `Small G B`. Every nonabelian simple quotient
of every subgroup of G has natural log order at most B. In particular,
this holds for every solvable group. The hypothesis is inherited by
subgroups and quotient images. [Extension](Extension.lean) proves it
is also preserved by extensions, so an arbitrarily long normal series
with solvable or bounded-order factors suffices.

## Elementary group bounds

* [Cosets](Cosets.lean) counts mutually commuting subgroups L with
  a commutator outside M. The count is at most 4 log [G:M]. Choose
  a maximal subfamily for which one can pack at least two to the
  power of the family size distinct cosets using their product.
  Every element x in an unchosen subgroup can be multiplied by an
  element z of the chosen product so that xz is in M. For a witness
  [x,y] outside M, trying the same with y and a product w of other
  unchosen subgroups would give [xz,yw] = [x,y] in M. Thus the
  complementary family admits a packing too.
* [Atom](Atom.lean) and [Component](Component.lean) split a perfect
  normal subgroup minimal outside its center into a single orbit of
  pairwise commuting perfect subgroups, each simple modulo its center.
  The proof uses the three subgroups lemma.
* [Centralizer](Centralizer.lean) counts conjugation maps on L by
  recording its conjugate and the images of a short generating set.
  The natural log of the centralizer index is at most the log of the
  orbit size plus twice the square of the log order of L.
* [Primitive](Primitive.lean) works in the faithful permutation image
  on the cosets of a maximal subgroup M. A minimal normal subgroup is
  transitive and its centralizer has size at most the degree. In the
  nonabelian case every component is counted by the packing bound.
  [Refine](Refine.lean) deduces that every subgroup of log index u
  contains a subnormal subgroup of log index at most u(1 + 32B²u),
  provided B ≥ 1.
* [Core](Core.lean) maximizes a product of a normal class-two subgroup
  and a conjugation-stable family of commuting perfect components.
  A minimal normal witness to failure of self-centralization would
  either enlarge the class-two subgroup or supply another orbit.
  [Estimate](Estimate.lean) bounds the order of a faithful matrix
  group in terms of its abelian normal subgroups, simple sections,
  number of components and dimension.

## Representation bounds

[Double](Double.lean) uses the average of a positive matrix. For an
irreducible representation U, if D U(g) R vanishes for all g and
D is nonzero then R is zero. For a factor with noncommuting images
X and Y, suppose P + X R = 0 with P and R commuting with the factor.
Then (XY − YX) R = 0. The commuting factorization of the group allows
inserting U(g) in this identity. Thus (P,R) ↦ P + X R is injective.
The space of matrices commuting with one additional active factor
has at most half the previous dimension.

[Support](Support.lean) deduces that at most 4 log d perfect factors
can be active in one irreducible of degree d, even when the commuting
product is given through a quotient with kernel acting trivially.
[Types](Types.lean) passes between representations and their
irreducible constituents.

## A fixed test and the inverse theorem

[Coverage](Coverage.lean) uses transitivity of the action on the types
of a normal subgroup. [Pair](Pair.lean) applies the support bound to
a pair of representations with a jointly faithful quotient. If the
sum of the degrees is d and every component orbit has size at most m,
the pair sees at most 8m log d components. A single orbit of size
greater than 4 log d forces multiple types on at least one side.

[Stage](Stage.lean) gives three alternatives in the joint image.

* A large abelian normal subgroup gives the abelian restriction step.
* A large component orbit gives the [centralizer test](../ComponentTest/README.md).
* In the remaining case the order estimate is small enough to use
  the kernel of the joint representation.

A recursive step divides both degrees by the index of a proper subgroup.
[Fixed](Fixed.lean) proves a total log index bound 2·10²⁷ t¹⁴ for one
subgroup test and 10⁵⁷ t³⁰ for a subnormal refinement. Here t ≥ 1
bounds the logs of the sum of the degrees, the orders of all eigenvalues
and the orders of the nonabelian simple sections. The precise conclusions
in [Certificate](../Interaction/Tensor/Certificate.lean) quantify over
every noise representation of degree at most exp(t/3) that stays
irreducible on the chosen subgroup.

[Inverse](Inverse.lean) takes t = K⁷ in the fixed test. That test feeds
the [character monoid](../CharacterMonoid/README.md) and the proof of
the [two-thirds inverse theorem](../TwoThirds/Inverse.lean). The
[descent](../SectionDescent/README.md) then gives a constant coset and
a protocol with explicit dependence on the simple sections.
