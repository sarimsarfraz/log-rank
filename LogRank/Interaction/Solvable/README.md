# Solvable linear groups and small vector orbits

All declarations here are in `LogRank.Interaction.Solvable`. Logarithms
are natural. G is finite and solvable. The matrix representations are
unitary over the complex numbers.

## Statements

* [Order.lean](Order.lean), `order_bound`. Suppose a faithful
  representation has dimension d and every abelian normal subgroup of
  G has logarithmic order at most B. Then log |G| ≤ T + 2T² where
  T = B(1 + 4 log d). No eigenvalue hypothesis is used.
* [Vector.lean](Vector.lean), `small_unit_vector`. A representation of
  dimension d ≥ 1 in which every eigenvalue has order at most R has a
  unit vector with log orbit size at most log d + T + 2T² where
  T = (log R)(1 + 4 log d). The representation can have a kernel and
  can be reducible. `small_vector` gives the same estimate with a
  nonzero vector. `action_vector` works directly on a finite-dimensional
  complex inner product space.
* [Bounds.lean](Bounds.lean), `vectorCost_le`. The preceding expression
  is at most 137 L⁴ whenever 1 + log d ≤ L and log R ≤ 2L.
  In particular R = 2d² allows L = 1 + log d.

The results concern solvable groups. The proofs use closure under
subgroups and quotients. They do not assert that the resulting
stabilizer is subnormal.

## Proof of the order bound

[Core.lean](Core.lean) takes a maximal normal subgroup C of nilpotency
class at most two. If the centralizer of C is not contained in C,
choose a minimal normal H in the centralizer with H not contained in C.
Solvability gives [H,H] strictly smaller than H. Minimality now forces
[H,H] inside C. Since H commutes with C, the product CH is a larger
normal subgroup of class at most two. This contradiction proves that
C contains its centralizer.

For an irreducible representation of C, define its radical to be
the subgroup of elements acting by scalars. On this subgroup the
squared absolute character is the square of the degree. Off it there
is a nontrivial scalar commutator, and invariance under conjugation
forces the character to vanish. [Radical.lean](Radical.lean) proves
that the radical index equals the square of the degree, by character
orthogonality.

[ClassTwo.lean](ClassTwo.lean) starts with H = C and K = Z(C) and
maintains [C,H] ≤ K. While K is nontrivial, select a constituent of
the given faithful action that detects a nonidentity element of K.
Intersect K with its kernel and H with its radical. The order of K
drops by at least a factor of two, and the index cost for H is at
most d². When K is trivial, H lies in Z(C). Thus

    log |C| ≤ log |Z(C)| (1 + 4 log d) ≤ T.

Finally, C has a generating set of size at most 2 log |C|. Conjugation
by a member of G is determined on C by the images of these generators.
The kernel of conjugation has order at most |C| by the centralizer
property. [Order.lean](Order.lean) combines the two estimates.

## Proof of the vector bound

[Blocks.lean](Blocks.lean) chooses a nonzero subspace W of smallest
dimension whose distinct translates are orthogonal. Its stabilizer H
has index at most d. The action of H on W is primitive in the exact
sense that a smaller nonzero subspace with the same orthogonality
property would also be such a subspace for G.

[Primitive.lean](Primitive.lean) uses a common eigenspace of any
abelian normal subgroup. Its distinct translates are orthogonal,
so primitivity forces that subgroup to act by scalars.
[Image.lean](Image.lean) passes to the faithful image of H on W.
Its scalar subgroups embed into the complex units and are finite
cyclic, so the order of each is at most R. Apply the order bound
there. For any unit vector in W, the full G-orbit has size at most
the image order times the index of H. This is the count in
[Vector.lean](Vector.lean).
