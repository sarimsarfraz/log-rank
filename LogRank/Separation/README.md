# Separation by a single displacement

The [test](../SeparationSpec.lean) uses an abelian subgroup H of S,
a fixed nonidentity z in H and a set X of elements of S. For each
ordered pair of distinct x,y in X it asks for some h in H such that

    x h x⁻¹ = y (h z) y⁻¹.

[Protocol](Protocol.lean) shows |X| ≤ d for any faithful degree d
unitary representation of S. Choose an H-eigenvector whose eigenvalue
on z differs from one. For each pair, the displayed common group
element acts with different eigenvalues on the two translates of
this vector. They are orthogonal. Thus a lower bound on |X| gives
a degree bound, and log |S| ≤ 10⁶ log²(2|X|) suffices for the
[protocol](../Degree/README.md).

* [Indexed](Indexed.lean) lets the witnesses be given as a family.
  The equations force injectivity, since cancellation at equal
  translates would give z = 1.
* [Image](Image.lean) transports the construction along a homomorphism
  under which z survives.
* [FixedFree](FixedFree.lean) gives a sufficient normalizer criterion.
  Suppose A normalizes H and every nonidentity element of A fixes
  only the identity of H by conjugation. For each such automorphism
  σ the map h ↦ h⁻¹ σ(h) is a bijection of H. Use X = A.
* [Linear](Linear.lean) chooses the larger of two explicit families
  inside SL, one from column translations and one from diagonal
  scalings. It suffices that a specified transvection survive.
  The [combined test](../StructuralSpec.lean) assumes the convenient
  stronger condition that the kernel is central.

The argument proves a sufficient condition. The universal simple-group
alternative `SimpleSeparation` is an open input to this development.
