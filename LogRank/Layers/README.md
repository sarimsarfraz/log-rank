# Iterating over a normal series

The proof separates the choice of representatives from the estimates on
matrix entries. A map has width w if its matrix entries and all their
left translates span at most w dimensions over ℂ. This definition
applies to rectangular matrices too.

## The same exponent at every step

Take an upper irreducible representation U of degree d. A lower type
u of degree t occurs b times, and the orbit of types has cardinality e.
The degree identity is d = ebt. For isometric embeddings Jᵢ of the b
copies, the corresponding part of U(xy) is the sum over i of

    U(x) Jᵢ u(y) Jᵢ*.

Here x is the new representative and y is in the lower subgroup. Summing
over all types gives exactly U(xy) by [orthogonal completeness](Reconstruct.lean).
The dimension cost of U(x) Jᵢ is at most (eb)^40962 by the
[one-layer bound](../AltChart/README.md). By induction u(y) costs at
most t^40963. Their product therefore costs at most t d^40962. The
sum of b t over all types is d. [Cost](Cost.lean) proves that the new
dimension is at most d^40963. It includes a final decomposition for
an arbitrary representation with no irreducibility assumption.

## Cover and dimension

[Letter](Letter.lean) constructs one finite abelian parameter per
[series](../Chief/README.md) level. On all unselected levels it uses
the trivial group. [Prefix](Prefix.lean) proves surjectivity after
multiplication on the left by the common complement. The entries of
the complement representation cost at most d² dimensions. Hence
[Combine](Combine.lean) gives a total width at most d^40965.

[Profile](Profile.lean) obtains the required series from the list of
composition factors and a suitable normalizer estimate. Two applications
use different hypotheses.

* [Composition](../Composition/README.md) starts with the factors of the
  given group. It proves its normalizer bound by a [relative argument](../RelativeNormalizer/README.md).
* [Principle](Principle.lean) and [the finite group reduction](../Layers.lean)
  instead use a uniform [simple order hypothesis](../SimpleOrderSpec.lean).
  This gives a conditional theorem for all groups. The quadratic estimate
  implies the polylogarithmic one by [Simple](Simple.lean). Neither
  estimate is assumed as a Lean axiom.
