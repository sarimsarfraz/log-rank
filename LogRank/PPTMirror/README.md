# A simultaneous reflection for complex states

Import `LogRank.PPTMirror.Main`. The [statement](Spec.lean) of
`LogRank.PPT.Mirror.reflection` quantifies first over a finite-dimensional
state G. It chooses a state R on two copies with marginals G and Gᵀ.
**The same R works for all the following choices.**

Choose a basis indexing by triples I, J, K. Let ρ be the marginal of G
on I and J. Let ω retain I from the first copy of R and J from the
second. For each Hermitian T that is a contraction before and after
partial transpose on J,

    |tr(Tρ) − tr(Tᵀᴶ ω)| ≤ √(2 I(I : J | K)ᴳ).

The two traces are real. The conditional information in nats is the
sum of the JK and IK entropies minus the K and IJK entropies.
`nonneg` proves strong subadditivity in these coordinates, including
for singular G.

## Proof

* [Erase](Erase.lean) expresses the two partial traces as channels.
  [Square](Square.lean) verifies the common fourth corner and equality
  of the products along each path. This supplies the four-channel
  entropy comparison for positive definite G.
* [Pure](Pure.lean) vectorizes a complex matrix and computes both
  reduced matrices, including the transpose on the second one.
  On the vertical line of real part 1/2, the two conjugate exponents
  give a common pair of marginals. [Origin](Origin.lean) and
  [Cross](Cross.lean) give the two scores in the comparison.
* [Loss](Loss.lean) uses a continuous linear pairing with R.
  [Positive](Positive.lean) applies [simultaneous selection](../PPTTable/README.md)
  on the compact convex set with these marginals. The same candidate
  satisfies the inequalities for T and −T and every positive penalty
  parameter. Optimizing yields the square root, including zero loss
  when the conditional information vanishes.
* [Smooth](Smooth.lean) and [Main](Main.lean) approximate the input by
  positive definite states. A single convergent subsequence of the
  chosen R matrices works for all scores. Continuity gives the exact
  marginals and the bound at the original state.

This is an existence proof. It leaves the manuscript's particular
integral representation of R as a separate question.
