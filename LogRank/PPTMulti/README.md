# Separate symmetric extensions

Import `LogRank.PPTMulti.Operational`. In namespace `LogRank.PPT.Multi`,
[approximation](Main.lean) proves [Approximation 32](Spec.lean).

Take an arbitrary finite family of groups indexed by j. Group j
contains kⱼ copies of Bⱼ. The input is a joint state with a further
register A, invariant under separate permutations of the copies in
each group. Retain A and any mⱼ distinct copies in each group,
1 ≤ mⱼ ≤ kⱼ. With natural logarithms put

    Q = log(dim A) + ∑ⱼ mⱼ log(2 dim Bⱼ)
    S = ∑ⱼ mⱼ/kⱼ.

One finite mixture of products approximates this retained state.
Every product consists of a state on A and mⱼ repetitions of one state
on each Bⱼ. The mixture preserves **all one-site marginals exactly**.

* The error for every Hermitian test with operator norm at most one
  after every partial transpose is at most 32√(QS).
* [Measurement](Operational.lean) bounds the error in probability by
  16√(QS) for every binary measurement whose two outcomes stay positive
  after every partial transpose. [Center](Center.lean) proves the two
  test classes correspond under T = 2M−I. Masks select individual
  copies within groups. Complementation and ordinary transpose also
  allow selections including A.

## Proof

1. [Flags](../PPTFlags/README.md) are added once. The comparison
   [Close](Close.lean) is a closed constraint on the result of the
   real-linear flag removal, including the single-site equalities.
2. When QS ≤ 1/8, the requested samples fit in the last-quarter
   length windows. [Select lengths](../PPTCounts/README.md) before
   choosing any test. [Reflect](../PPTMirror/README.md) the retained
   state, [double the groups](../PPTTwins/README.md), flip flags on
   the new copies and [symmetrize](../PPTSwaps/README.md).
3. [Reflect](Reflect.lean) bounds the score change by the mean
   reflection error plus the [collision correction](../PPTSample/README.md)
   for sampling from the doubled groups. [Fraction](Fraction.lean)
   bounds the sum by 4√(QS) + 4QS ≤ (23/4)√(QS).
   For QS ≥ 1/8, [Step](Step.lean) doubles the whole input and uses
   the trivial error bound of two while retaining the marginal
   equalities.
4. Every length grows by a factor of at least 3/2. Thus S drops
   to at most 2S/3, while Q is unchanged. [Iteration](Iteration.lean)
   uses 23/4 + 32√(2/3) ≤ 32 to obtain the same error bound at every
   finite stage. The [separate exchangeability limit](../PPTLayers/README.md)
   gives a finite mixture under all the closed constraints. Removing
   flags from each product gives the asserted physical state.

For a single group with one sample, [the bipartite theorem](../PPTBi/README.md)
has a bound independent of dim B. The [finite verifier application](../PPTVerifier/README.md)
uses one sample from each of many groups.
