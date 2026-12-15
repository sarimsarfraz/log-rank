# Normalizers of transitive permutation groups

The target `lake build LogRank.PermNormalizer` proves two estimates
for faithful permutation actions on nonempty finite sets of size
at most r. Both use the natural-log bound
`10^5 * (1 + B + log r)^5` with B ≥ 1.

* `quotient` bounds every nonabelian simple section of D/T when
  T is a transitive normal subgroup of D.
* `profile` gives the same bound for the nonabelian composition
  factors of D with an exception for alternating groups of degree
  at least seven. Applying this to all subgroups in `sections`
  extends the statement to arbitrary simple sections.

The hypothesis [Dichotomy](../LinearNormalizer/Spec.lean) concerns
simple groups with faithful complex unitary representations of degree
at most r². Each nonabelian such group must be small at B or
isomorphic to an alternating group of degree at least seven. This
input is explicit and has not been proved here. The proof uses no
primitive permutation group classification as a separate input.

## The primitive argument

[Primitive](Primitive.lean) chooses a minimal ambient normal subgroup
N **inside** T. Primitivity makes N transitive. For T trivial,
transitivity already forces a one-point action. In all cases the
entire log index of T satisfies the budget.

* An abelian transitive subgroup centralizes itself, and the
  centralizer of any transitive subgroup has order at most the
  degree. Evaluation at one point is injective.
* A nonabelian minimal normal subgroup is a direct power of a
  nonabelian simple group S by [the normal-interval
  theorem](../Chief/Decompose.lean). No coordinate group can
  fix a point since it is normal in N. [Packing](Packing.lean)
  uses the two [coset packings](../Sections/Cosets.lean) to bound
  the number of copies by four times the log of the degree.
* [Permutation matrices](Representation.lean) give an ordinary
  faithful unitary representation of S. If S is small, the order
  of N has small logarithm. A short generating set bounds the
  number of conjugation actions on N.
* For t copies of a large alternating group, [Outer](Outer.lean)
  counts the automorphism complement using at most t! times 2^t
  records. Every coset of N has a representative acting via this
  complement. The fiber over each action has cardinality at most
  the degree by the same centralizer argument.

[Estimate](Estimate.lean) and [Minimal](Minimal.lean) collect these
bounds. The [block and orbit reductions](../Imprimitive/README.md)
then imply the unrestricted permutation statements at the same
cost. [Projection](../Chief/Projection.lean) handles the block
kernel directly by commutators.

Sixteen axiom checks through `series` passed with only
`propext`, `Classical.choice` and `Quot.sound`.
