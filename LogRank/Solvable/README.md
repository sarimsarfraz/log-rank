# Solvable multiplication matrices

[SolvableSpec](../SolvableSpec.lean) uses Mathlib's solvability predicate,
the full real sign matrix, ordinary matrix rank and binary communication
trees. [Solvable](../Solvable.lean) closes all the statements. The
constants are independent of derived length, group order and exponent.

1. [Interaction](../Interaction/README.md) tests all small noise factors
   at low subgroup cost. The conjugacy, entropy and orbit bounds used here
   are proved for finite solvable groups.
2. [Fold](Fold.lean) assigns a penalty to each Fourier label according to
   its degree. A failed test yields a subnormal restriction on a translate
   with smaller potential. [BiasProtocol](BiasProtocol.lean) handles small
   Fourier weight directly.
3. [CharacterMonoid](../CharacterMonoid/README.md) turns irreducible
   character products into sums in a finite monoid. Under the no-fold
   hypothesis one can usually distinguish two shifts of a lazy walk,
   and recover the remaining sum after seeing a summand and the total.
4. [MonoidHeat](../MonoidHeat/README.md) gives short observations and
   [MonoidRows](../MonoidRows/README.md) controls the dependence between
   output labels and input slots in a coupling conditioned on the sum.
5. [SolvableSquare](../SolvableSquare/README.md) proves the missing
   [inverse estimate](InverseSpec.lean) by comparing upper and lower
   bounds on the coefficient norm of a polynomial square.
6. [High](High/README.md) gives explicit constants for the iteration
   and converts cheap monochromatic cosets to a bit protocol.
   [Products](../Products.lean) handles ordered products in which the
   factors need not commute. The rank in the budget is always measured
   on the original full matrix.
