# Explicit bounds for addition

[StretchedSpec](../StretchedSpec.lean) contains the sign and product-cover
statements. [RangeSpec](RangeSpec.lean) treats real and complex outputs.
[ArraySpec](../ArraySpec.lean) defines coset loss and the precise
quantitative inverse theorem, including arrays of arbitrary norm.

## Proof map

1. [Heat](../Heat/README.md) uses a finite discrete walk to control
   uncertainty about one summand after observing a partial sum.
   [Short](../Heat/Short.lean) uses a symmetrized noise law, keeping the
   original support in the hypothesis on cosets.
2. [Select](Select.lean) chooses the number of summands. A bound on
   the posterior distance between two coordinates and their independent
   copies follows from the entropy of one summand along the walk.
3. [Strong](Strong.lean) and [Parents](Parents.lean) bound the number
   of influential input positions of an output letter. [Symmetry](Symmetry.lean)
   and [Neighbors](Neighbors.lean) bound the cost of exceptional pairs.
   These estimates apply to actual conditional samples. They do not
   postulate independence inside a fiber of the sum.
4. [Twist](Twist.lean), [Fine](Fine.lean) and [Mass](Mass.lean) lower
   bound the expected coefficient norm of the polynomial assigning a
   variable to each input slot. Fourier inversion in an auxiliary
   character recovers the contribution of one predicted letter per
   set of slots. This works even when several letters give the same
   monomial.
5. [Square](Square.lean) upper bounds the expected norm of the polynomial
   square. All good ordered pairs with the same sum have the same
   monomial, counting multiplicities. Use one such monomial per sum.
   Charge exceptional pairs twice and pay the posterior error once.
   The twist is constant on each sum.
6. [Lower](Lower.lean) uses the [coefficient inequality](../Inventory/Coefficients.lean)
   and an explicit numerical margin. [Compare](Compare.lean) and
   [Inverse](Inverse.lean) prove the lower bound exp(−30 D²) for normalized
   complex arrays. [Array](Array.lean) removes the normalization.
7. [Cost](Sign/Cost.lean) balances the threshold with the Fourier support.
   For u = log(2r)^(1/4), choose d = floor(u / (28 · 10⁹)) and
   log K = 56 · 10⁹ u³. If d = 0, querying the whole support is affordable.
   [Queries](Sign/Queries.lean) then uses the sign-square identity,
   the character order bound, and the cost of a branch. [Covers](Sign/Covers.lean)
   and [Range](Range.lean) give the extensions.

All entropies here use natural logarithms. Query costs use bits, with
the exact worst-case budget in [Challenge](../../Challenge.lean).
