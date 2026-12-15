# Classical factors

`LogRank.ClassicalDegreeSpec` states the public theorem. Its explicit coordinate
definitions are in `FormsSpec`. The result `LogRank.classical_two_thirds` in
`LogRank.ClassicalDegree` gives the deterministic protocol when every nonabelian
simple composition factor satisfies `ClassicalFactor`. The case split is also
available as `ClassicalFactor.quadratic` for inclusion in longer lists.

The two families added to `ListedFactor` use determinant-one stabilizers of
explicit forms. Each admits all central quotients of the stabilizer or of its
derived subgroup. Write a vector as (x,y,z), where x,y have dimension n and z
has dimension t.

* The quadratic model is x · y + q(z) over any finite field, with n ≥ 2 and
  t ≤ n. In particular the quadratic form itself is preserved in characteristic
  two.
* In the Hermitian model use the pairing c σ(x) · y′ plus its conjugate
  transpose and a tail h(z,z′). Here σ is a nontrivial involution, n ≥ 1 and
  t ≤ max(n,2). The estimate still holds without nondegeneracy assumptions on
  the tail or the pairing.

These are sufficient structural hypotheses. This result does not use a
classification theorem, prove the simplicity of a model or identify arbitrary
abstract simple groups with these models.

## Proof map

1. `Blocks` and `Forms` give an injective homomorphism from SL(n) using A, the
   inverse transpose of σ(A), and an identity on the tail.
2. `Perfect` proves perfectness of SL(n) for n ≥ 3 by elementary matrix
   commutators. `Order` adds the two-dimensional cases. For fields with at
   most three elements the exceptional case follows by counting matrices.
3. `Fixed` bounds the finite field size by the square of its fixed subfield
   size via two trace coordinates. `Pair` and `RankOne` embed SL(2) over the
   fixed field into the single-pair stabilizer using a skew coefficient.
4. Combining those maps with `SimpleDegree.cover_bound` gives
   log |S| ≤ 162 log²(2d) for every faithful complex unitary representation
   of positive degree d of each central quotient S. The main module applies
   `quadratic_factor_two_thirds`.

The Lake target `LogRank.ClassicalDegree` built without warnings. Each public
order estimate and the protocol theorem was checked using `#print axioms`.
The only dependencies reported were `propext`, `Classical.choice` and
`Quot.sound`. Integrated replay is tracked in the project status.

## Standard unitary realization

`LogRank.ClassicalDegree.Standard` provides the direct corollary
`ClassicalFactor.of_standard` for Mathlib's `Matrix.specialUnitaryGroup m F`
over a finite field with nontrivial involution. It also proves
`ClassicalDegree.standard_order` with the same constant 162.

`Norm` proves surjectivity of the norm onto the fixed units by an explicit
norm-one identity and counting. `Change` transports the determinant-one
group under a change of basis. `Basis` uses two distinct elements of norm
−1 to provide the change, leaving at most one tail coordinate. The
identification works in every characteristic. The separate Lake target
built cleanly and 15 local axiom checks found only the three standard
axioms.

## Arbitrary nonsingular quadratic forms

`LogRank.ClassicalDegree.Structural` supplies
`LogRank.StructuralFactor.of_nonsingular` in every dimension. A nonabelian
simple central quotient of the determinant-one stabilizer or its derived
group satisfies the structural alternative. `Nonsingular Q` means that
a vector in the polar radical which also has quadratic value zero must
itself be zero. This works even if the polar radical is a line in
characteristic two.

* `Isotropy`, `Plane` and `Witt` split off hyperbolic pairs until the
  remaining form is anisotropic. The proof that the tail has dimension at
  most two uses the count of squares in a finite field. No classification
  of forms is assumed.
* `Transfer` and `Orthogonal` transport the isometry group under the
  resulting linear equivalence. Dimension at least five guarantees the
  two hyperbolic pairs needed by the block embedding.
* `OrthogonalRoot` and `OrthogonalWeyl` treat a single hyperbolic pair
  with a nonempty anisotropic tail. Explicit additive isometries and an
  element inverting a torus give all square dilations inside the derived
  group. `SquareDilation` and `Torus` turn these into estimates and
  separation witnesses. `Nonsingular` combines the bounds with constant
  162 in all dimensions at least three.
* `Binary` proves that the squares of all determinant-one isometries of a
  nonsingular binary quadratic form lie in one commutative algebra. This
  excludes nonabelian simple quotients in the remaining dimensions.

The Lake targets `LogRank.ClassicalDegree.Nonsingular` and
`LogRank.ClassicalDegree.Structural` each built cleanly. Twenty local
axiom checks for the order bounds and nine for the structural reduction
reported only the three standard axioms.
