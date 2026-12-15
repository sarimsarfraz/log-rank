# Detecting interactions of irreducible tensor factors

All groups are finite. The basic representation type is a family of
unitary matrices. The condition `Scalar` says that only scalar matrices
commute with every matrix of the representation.

* Hidden bounds the information in a list with one special entry.
  Orbit converts this to a bound on the index of a stable subgroup.
  Transport combines the estimates using the laws on two endpoints.
* Clifford studies the irreducible constituents on a normal subgroup.
  Character twists act on their labels. The fiber of a twist has size
  at most the square of the degree by character orthogonality.
  Randomizing uniformly in that fiber respects both marginal laws.
* Solvable bounds the order of a finite solvable linear group via
  an abelian normal subgroup. Refine produces subnormal tests using the
  action on a minimal normal elementary abelian subgroup.
* Tensor works directly with intertwiners. Its kernel test applies
  when the quotient detected by two fixed factors is small. Its
  global cancellation lemma handles zeros of characters.

The closed statement is [FixedFactors](Tensor/Fixed.lean). Given two
irreducibles X and Y, put u equal to the sum of the dimensions. Let R
bound the orders of all their eigenvalues. For a noise dimension bound v,
write t = 1 + log u + log R + 3 log v. There is one subnormal subgroup
of natural log index at most 10⁵⁰ t²⁴. For all unitary W and Z of positive
dimensions at most v remaining irreducible on that subgroup, every
nonzero intertwiner between the products forces W and Z to agree on
the subgroup up to equivalence. With W = Z every product intertwiner
is identity on W tensored with an intertwiner between the fixed factors.

The proof of [fixed_test](Tensor.lean) uses strong induction on the
first fixed dimension. A large normal abelian section supplies paired
weights. Clifford descent compares constituent projections by averaging
their partial characters. A singleton orbit bounds the size of the
section. A larger common orbit replaces both factors by irreducibles
on a stabilizer, reducing both dimensions by the same index. One
intersection of subgroups suffices to lift the recursive certificate.
Finally a subnormal refinement preserves the certificate. The numerical
pairing identities give actual matrix intertwiners in [Pure](Tensor/Pure.lean).
