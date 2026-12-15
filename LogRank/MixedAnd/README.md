# Sparse AND evaluation with private inputs

Import `LogRank.MixedAnd.Boolean` and `LogRank.MixedAnd.Closed` for the
full set of results. The declarations live in `LogRank.MixedAnd`.
These modules formalize the results in `lower/mixed-and.md` and
`lower/private-and.md`. All costs count binary messages with a common
Boolean output at the leaves of [Protocol](../../Challenge.lean).

## Mixed coefficients

Alice and Bob know sets P(x) and Q(y), respectively. A public dictionary
attaches a finite support T(a) to each label a. Its coefficient H(a,x,y)
may depend on both inputs. A term contributes exactly when T(a) is
contained in the set being evaluated. Booleanity is required only for
subsets of P(x) ∩ Q(y).

[Boolean](Boolean.lean) proves `mixed_zero_one`. A free constant term and
the contributing coefficients give a 0,1 output. Let r be the number of
labels and W the sum of the real ranks of their coefficient matrices,
each restricted to the rows and columns containing that support. Take
r + 2 ≤ 2ᵈ and W < 2ᵉ. Suppose the parties can evaluate a publicly given
set Z at cost c whenever it is covered by at most 2,000,000 e d⁶ + 1
original labels. Correctness at Z is required only when both inputs
contain Z. The cost to evaluate the actual intersection is at most

    c + 3,000,000 e d⁶ + 6,000 e c d³.

Thus d = ⌈log₂(2+r)⌉ and e = ⌈log₂(2+W)⌉ give the claimed bound.
[Main](Main.lean) proves the sign version `mixed_weighted`, allowing
empty and repeated supports. It needs only r + 1 ≤ 2ᵈ, d ≥ 1 and counts
only nonempty supports in W. The specialization `mixed` implements
[Mixed](Spec.lean), using a common bound R on r and the sum of ambient
ranks. Its looser eighth-power budget is the interface for the inverse
semigroup application.

### Proof and audit

* [Core](Core.lean) tracks a public rectangle, an anchor known to be
  present on both sides, and the residual polynomial. Zero-rank terms
  may stay in the dictionary with zero weight. [Linear](Linear.lean)
  derives the strip inequality from Sylvester's rank inequality.
  [Residual](Residual.lean) adds coefficients with equal residual sets
  and proves that neither total rank nor any fixed containment frequency
  increases when setting a batch to one.
* [Batch](Batch.lean) measures every probe against the weights at the
  start of its batch. Each probe covers more than a 1/(400 d²) fraction
  of that mass. Either player can name **any** failed probe, since
  discarding all earlier successful probes still gives that rank drop.
  Each simulated success consumes a member of the finite difference
  [catalog](Catalog.lean). When the catalog is exhausted, a successful
  batch either loses at least a quarter of the mass or reaches the
  smooth case. [Cover](Cover.lean) uses greedy incidence counting to
  cover each successful batch. Failed batches leave the anchor unchanged.
* [Witness](Witness.lean) takes the one-leaves of a comparison of two
  public evaluations. [Messages](Messages.lean) implements repeated
  deletion using short descriptions of restrictions. A surviving
  [path](Path.lean) has a common pair of inputs one round earlier, with
  both remaining strips above three quarters of the original mass.
  The intersection retains more than half. Its actual restricted ranks
  provide the weights for the next choice. The
  [sampling obstruction](../MixedSampling.lean) rules out a full path.
  Thus [Smooth](Smooth.lean) can always charge a quarter-rank reduction
  to a single message describing a deletion.
* [Recursion](Recursion.lean) bounds each phase by 400 d² batches and at
  most one smooth reduction. Three phases more than halve positive
  mass. At zero mass one evaluation at the public anchor suffices.

## Private coefficients

[Private](Private.lean) proves `private_and` at cost 32,000 d⁶ for
d = ⌈log₂(2+r)⌉. Bob owns the coefficients. Only subsets of allowed Alice
inputs need Boolean values. Both input types can be infinite because each
party can select a representative of its finite response pattern.

The more general `private_range` allows arbitrary private Boolean decoding
of a real polynomial that takes at most q values below each allowed
input, q ≥ 1. The value set may depend on the pair. The bound is
2,000 q⁴ d⁶. [Interpolation](Private/Interpolation.lean) tests equality
to a baseline only in the sensitive-block argument. The protocol keeps
the original dictionary.

[Residual](Private/Residual.lean) bounds how many supports lose uniqueness
after setting coordinates to one. Each [isolated](Private/Isolation.lean)
position in a tuple supplies a disjoint sensitive block. The
[history](Private/History.lean) and [survival](Private/Survival.lean)
proofs use [finite counting](Private/Counting.lean) over replacement of
one tuple entry. Simultaneous survival would give 4((dq)²+1) isolated
positions, contradicting sensitivity. [State](Private/State.lean) proves
that deleting inactive terms preserves the entire currently allowed
downward closure. [Play](Private/Play.lean) accounts for all deletion
messages and the final bit.

## Matrix applications

* [Dictionary](Dictionary.lean) proves `Dictionary.protocol` for r Boolean
  row predicates. Each column is affine in the predicates and takes at
  most q values on nonempty intersections of their row patterns.
  The cost is at most 2,000 q⁴ d⁶. Conversely, `dictionary_of_protocol`
  uses at most 2ⁿ predicates and two values for a cost-n protocol.
* [Applications](Applications.lean) proves `intersection_basis` at cost
  32,000 ⌈log₂(2+R)⌉⁶ for 0,1 rank R. Pairwise intersection closure is
  needed only on a rank-sized independent family of original columns.
  The theorem `dictionary_equivalence` identifies the unrestricted
  [log-rank conjecture](../Switching/Spec.lean) with the existence of
  dictionaries of size exponential in a polylogarithm of the rank, with
  either two or polylogarithmically many values on intersections.
  The existence of such dictionaries for unrestricted rank remains open.
* [Closed](Closed.lean) proves `intersection_rows` at the sharper cost
  ⌈log₂(R+1)⌉ + 1 when entire rows are closed under intersection.
  The distinct nonzero columns are linearly independent.

## Verification

The two build targets below include both proofs and their applications.

    . scripts/env.sh
    lake build LogRank.MixedAnd.Boolean LogRank.MixedAnd.Closed

The headline proofs use only `propext`, `Classical.choice` and
`Quot.sound` in the Lean axiom report.
