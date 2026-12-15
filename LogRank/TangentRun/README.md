# Reusing the test for a full block

[Complete](Complete.lean) proves `LogRank.tangent_bound` by applying
[the block argument](Main.lean) to [the search theorem](../TangentCoarse/Main.lean).
[Search](../TangentCoarse/Spec.lean) provides uniform constants and a
test chosen before any of the trial fields. A fresh test chosen separately
for every step would not suffice.

1. [Initial](Initial.lean) starts with the empty alphabet. The nuclear
   norm of the weighted stack times the fixed square root is at least
   1/2. [Regular](Regular.lean) controls fluctuations for the law changes
   allowed by the [budget](../TangentBudget/README.md).
2. [Prepare](Prepare.lean) gets variation in a bounded metric, stores
   half the transformed field in a small coordinate space, and invokes
   the search theorem. [Block](Block.lean) keeps the chosen test,
   decoder, metric and clipping matrix fixed. The [payoff proof](../TangentClip/README.md)
   now works on each admissible trial law.
3. [Prefix](Prefix.lean) keeps a contraction Q recovering the original
   rows on the current support. After appending a new alphabet one
   [composes Q with the old-row projection](Projection.lean). This works
   even though row types change at every step.
4. The lower bound on the squared nuclear norm is quantified over **all**
   terminal laws supported on the current set and within budget from the
   test law. [Play](Play.lean) extends this invariant one step. An
   average estimate confined to the intermediate law would not justify
   a lower bound after further conditioning.
5. [Finish](Finish.lean) chooses the next regularized law and applies
   the invariant there, proving doubling. [Iterate](Iterate.lean) obtains
   a lower bound of 2ᴺ/2 while the Frobenius norm bounds force an upper
   bound of 2H. The numerical schedule makes these incompatible.

[Exclusion](Main.lean) combines the search with the numerical schedule
and regularization. The [balance dichotomy](../TangentBalance/README.md)
and [protocol argument](../TangentBridge/README.md) then give the stated
conclusion for all ranks. [Universal](Universal.lean) removes the
logarithm shift for rank at least two, compares asymptotics and treats
finite restrictions of arbitrary product problems.
