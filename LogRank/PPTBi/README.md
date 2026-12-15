# One symmetric extension

Import `LogRank.PPTBi.Operational`. In namespace `LogRank.PPT.Bi`,
[approximation](Main.lean) gives a separable state W for every marginal
ρ on A and one of k exchangeable B sites. It preserves the A and B
marginals exactly. The original joint extension can be any density
matrix invariant under permutations of the k sites.

For every Hermitian contraction T whose partial transpose on B is
also a contraction, the same W satisfies

    |tr(Tρ) − tr(TW)| ≤ 11 √(log(dim A) / k).

The logarithm is natural. The bound is independent of dim B. It
includes k = 1 and vanishes when dim A = 1.
[Measurement](Operational.lean) replaces T by any effect E for which
both E and I−E are positive before and after partial transpose, with
constant 11/2. [Center](Center.lean) proves the exact correspondence
T = 2E−I in both directions.

## Proof

1. Use [one extra bit per site](../PPTFlags/README.md). Its value
   tells the lifted test whether to transpose its B component.
   [Close](Close.lean) imposes the marginal and test conditions on
   matrices after flag removal. During the iteration this linear
   operation can produce a matrix whose positivity is unknown.
2. The [entropy potential](../PPTView/Range.lean) on A and a prefix
   is the entropy of the prefix minus the joint entropy. Its magnitude
   is at most log(dim A). Its increments are nonnegative conditional
   informations. [Prefix selection](../PPTView/Prefix.lean) supplies
   ℓ ≥ 3k/4 with the increment at most 8 log(dim A)/k for each site
   of the chosen prefix.
3. Use [reflection](../PPTMirror/README.md) once on this prefix.
   Keep the old A, flip the bits on the second copy and symmetrize.
   [Pair](Pair.lean) and [Average](Average.lean) check the marginals
   on each half. Only the second half incurs the reflection error.
   Thus [Step](Step.lean) produces 2ℓ sites at a cost of at most
   2 √(log(dim A)/k), simultaneously for every lifted test.
4. [Length](Length.lean) uses 2 + 11√(2/3) ≤ 11. Induction gives
   arbitrarily long symmetric extensions within one fixed closed set.
   [The qualitative de Finetti theorem](../PPTInfinite/README.md)
   gives a separable matrix in that set. Removing its flags is now
   justified on each product of the convex combination.
