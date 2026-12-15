# Restriction and degree potential

Import `LogRank.Solvable.Fold`. All results here live in
`LogRank.GroupEntropy.Table`. The hypotheses on a table include the
irreducible coefficient identities. The construction `unitaryTable`
supplies such tables for arbitrary finite groups.

* `Spec` defines `DegreeReps` by a scalar commutant on restriction and
  pairwise distinct restricted characters. The cost in `DegreeNoFold`
  and `DegreeNoFoldSubnormal` is the natural logarithm of the subgroup
  index. The potential weights each label by one plus the base-two
  logarithm of its degree.
* `Critical`, `Normal` and `Half` handle restriction through a subnormal
  chain. On a normal step all constituents have the same dimension by
  conjugation. If the restriction fails the scalar test, there are at
  least two constituents counted with multiplicity. Induction down the
  chain applies this halving at the first such step.
* `Potential`, `Packets` and `Estimate` turn the degree bound and the
  collisions between good restrictions into an averaged loss on cosets.
  `Optimal` proves that keeping a heaviest good label in each class
  minimizes discarded mass. The discarded mass can only increase as the
  subgroup shrinks.
* `degree_fold_loss` finds a coset where the drop is at least the original
  Fourier magnitude times the sum of bad mass and half the collision
  mass. The theorem assumes subnormality and works in every finite group.
  `degree_fold_violation_subnormal` gives the strict bound when the test
  fails. For a solvable ambient group, `degree_fold_violation` uses
  `Interaction.Refine.small_refinement` to handle an arbitrary violating
  subgroup of cost at most B, with final cost at most B(1+2B).
