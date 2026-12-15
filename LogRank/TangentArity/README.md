# An inverse theorem for entropy increments

[Marginals](Marginals.lean) gives `LogRank.TangentArity.inverse_matrix`.
For the mean projector Σ of a real unit field, put U = 2+D/e.
The constants B and H are absolute. Write Q = ⌈m^(U^B)⌉.
The hypotheses are Σ ≤ 2I/d, K^(e/2000) ≤ d ≤ K^D,
scalar concentration at rate e for powers 1 through 2Q, and

* log m ≥ U^H + log(2+(D+1)log K) and log K ≥ (U log m)^H
* H(Σ) + H(ρₘ₋₁) − H(ρₘ) ≥ 1.3 log m for the copy states ρⱼ.

A real contraction F into q factors, 2 ≤ q ≤ U^B, has every
one-factor marginal of FΣFᵀ at most K^(−e/10⁵)I. Each factor has
dimension at most d^Q. With probability at least exp(−K^(e/5)),
some product of ball vectors has absolute overlap at least
m^(−q^1200) with the output. The threshold depends on the actual q.

[Increment](Increment.lean) proves this in coordinates. Symmetrizing
each test and evaluating the partial trace gives the matrix version.
[Main](Main.lean) supplies the [two statements used in the search](Spec.lean)
under a hypothesis on the average increment and stronger size thresholds.
[Small-factor selection](../TangentFactor/README.md) changes the law
for the pointwise overlap and keeps the marginal bound on the original law.

## Proof

1. [Deficit](Deficit.lean) puts E(j) = j H(Σ) − H(ρⱼ). Its increments
   increase. The [recurrence](Recurrence.lean) amplifies a large one
   until it exceeds the [two-state information bound](Scope.lean).
   The [schedule](../TangentChoice/README.md) bounds every order used.
2. [Price](Price.lean) approximates each increment by a clipped score
   from a projective measurement. The proof groups eigenvalues of the
   companion state into logarithmic intervals and controls the cost of
   pinching with a [summable prior](Prior.lean). [Insertion](Insertion.lean)
   uses two finite sums of exponential functions. The uniform boundary
   estimate permits the [three-lines theorem](Strip.lean). [Bridge](Bridge.lean)
   turns the derivative at zero into the recurrence inequality.
3. Each [cut](OneCut.lean) splits a reshaped real coefficient by spectrum.
   [Low](Low.lean) conditions on a violation and regularizes one witness
   direction. [Preparation](Preparation.lean) combines all cuts into one
   [binary correction](Mark.lean) of the distinguished input. Its mean
   derivative loss is at most one.
4. [Trial](Trial.lean) assigns one diffuse slot to each factor and carries
   the free slots in a single factor. [Fixed](Fixed.lean) handles zero
   or one diffuse slot separately. [Grouped](Grouped.lean) takes a net on
   the high subspace and stops the [expansion](../TangentTaylor/Main.lean)
   at the prescribed number of diffuse slots. The remaining directions
   may vary with the mark.
5. [Gaussian](Gaussian.lean) bounds the fully symmetric projection using
   finite sums of [roots of unity](Circle.lean) and [transport](Transport.lean).
   [The final argument](../TangentFinish/README.md) applies that bound
   on independent inputs and verifies that the projection fixes the
   original repeated inputs.
