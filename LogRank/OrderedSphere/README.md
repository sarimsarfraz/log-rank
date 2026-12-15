# Cospherical ordered sums

The statement in [Spec.lean](Spec.lean) and proof in [Protocol.lean](Protocol.lean)
use the namespace `LogRank.Ordered.Sphere`. Import
`LogRank.OrderedSphere.Protocol` for the complete result.

For each input pair the path may have a different center, radius and affine
hull. The full vector increment at each step must be computable privately by
Bob in at most `c` bits. Put `d = Nat.clog 2 (2+m) + c`, and assume each
path's affine dimension is **strictly less** than `k`.

* `sphere_sums : SphereSums` and `explicit` compute the final vector from a
  zero start in at most `(8192 * d^3)^(k-1)` bits.
* `displacement` gives the same bound on the difference of the positions at
  any two ordered times in the path. The starting point is arbitrary.
* `fixed_dimension` gives the exponent `Module.finrank ℝ E` in a finite
  dimensional ambient space. The first two statements work in any real
  inner product space, without a completeness assumption.

## Why the witness argument works

1. [Minor.lean](Minor.lean) extracts a nonsingular square minor from
   independent columns on an arbitrary index type. It picks a basis of
   rows in a finite dimensional vector space.
2. [Affine.lean](Affine.lean) characterizes affine independence by linear
   independence of the columns of all affine observations. Constant
   observations test that the coefficients sum to zero. Linear observations
   test that the weighted vector sum vanishes. The common detector therefore
   needs only degree-one probes.
3. [Rigidity.lean](Rigidity.lean) compares two possible Alice inputs for
   the same Bob input. At a marker, subtracting equal-radius identities
   shows that the difference between the shifted centers is orthogonal to
   each recorded relative position. If any other relative position violated
   this orthogonality, adjoining it would produce a larger independent
   tuple. Applying the argument at the two markers forces the difference
   between the two proposed displacements to be orthogonal to itself.
4. [Main.lean](Main.lean) supplies the witness rules and proves the affine
   dimension bound excludes any independent tuple of size `k+1`. The span
   of directions of a finite path is finite dimensional even when the
   ambient space is infinite dimensional.
5. [Protocol.lean](Protocol.lean) uses the shared ordered-path recursion
   to produce actual binary protocols. The result computes a private
   vector at Bob's leaf.

The theorem develops Section 4 of the campaign's `lower/ordered-sums.md`.
It uses the shared ordered-path modules, without assuming any form of
the log-rank conjecture.

[Refined.lean](Refined.lean) gives `fine` and `fine_displacement` at cost
`(8192 d²)^(k-1) * (k-1)! * d`. In ambient dimension n,
`fine_fixed_dimension` gives logarithmic exponent `2n+1`.
