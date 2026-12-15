# Private walks with no charge for length

The [finite specifications](../PrivateWalkSpec.lean) and
[unrestricted input theorem](Uniform.lean) use a binary tree with
Bob-local output. Each message is one bit. No real vector or index is a
unit-cost message. Bob can announce any Boolean function of his answer and
input in one extra bit.

## What is proved

* One public dictionary gives R Boolean predicates on Alice's input.
  Bob has a finite list of labels and weights in any real vector space.
  Each active predicate adds its weight. On every allowed pair at most k
  distinct partial sums occur, counting zero. The set of visited values can
  depend on both players. [Dictionary](Dictionary.lean) proves
  `dictionary_sums` and `polynomial_cost`. For K = max(2,k), a valid cost is

      (1024 K² (K+2))ᴷ ⌈log₂(2+R)⌉ᴷ.

  There is no bound on the length, order, repetitions or individual
  weights. The cost includes neither a list specification nor a common
  alphabet. [Uniform](Uniform.lean) proves `universal` for **one tree**
  handling every admissible finite word at once, even on an infinite set
  of rows.
* More generally, suppose a single c-bit protocol takes the time index
  and column as Bob's private input and returns the increment.
  [Main](Main.lean) proves `private_sums` at cost
  (1024 K² max(K,c+1))ᴷ. The separate theorem
  `arbitrary_displacement` in [Uniform](Uniform.lean) permits arbitrary
  input sets and private unbounded start and end times. Only the heights
  inside the selected interval are counted. Here the increment protocol
  has to work at every natural time.
* [Geometry](Geometry.lean) gives the sphere and algebraic versions.
  [Chords](Chords.lean) gives quadratic cost in c+1 for sets with unique
  nonzero chords, including strictly convex or concave graphs. Each
  column has a common set into which each row path can be translated.
  The translation can depend on the pair.
* [Equivalence](Equivalence.lean) proves both conjectures in
  [EquivalenceSpec](EquivalenceSpec.lean) equivalent to unrestricted
  log-rank. In the signed version every weight is ±1 and the partial sums
  lie in an integer interval [−B,B]. The protocol bound has degree
  max(2,2B+1) in the logarithm of dictionary size. A protocol gives
  positive words of height at most one by listing the applicable
  one-leaves. The existence of sufficiently small dictionaries at
  bounded height for every low-rank matrix is open.

## The two witnesses

We prove a stronger induction hypothesis. For any public row subset A,
one protocol evaluates every private interval on which **all** rows of A
have at most k heights. Its output is the displacement between endpoints.
For a single height this is zero. For larger k we use
[trace elimination](../Trace/README.md). A trace is a public subset of
rows. For each private column, we need enough traces on which its output
is constant. Specifically they must cover the support of some function
in a low-dimensional space that is nonzero somewhere on A.

1. [Request](Request.lean) gives a rank bound of 2ᶜ for the matrix of
   projected displacements on **all** intervals. Summing a common
   increment factorization changes only Bob's coefficients.
   One linear functional separates the finite set of possible answers.
2. [Space](Space.lean) represents each successful k-tuple by a nonzero
   determinant. It builds a common span for products of two such tests
   and the constant function. Its dimension is at most 2^(6k²d+1)
   when d ≥ max(k,c). The product enforces both tests simultaneously.
3. A D-bit lower-order protocol gives at most 2ᴰ public row projections
   by [Leaves](Leaves.lean). Choose a tuple with smallest successful
   radius about the left endpoint, over all rows in A. Every smaller
   radius fails on every row. Thus each displacement to a chosen time
   uses a lower-order interval and at most one extra increment.
   [Read](Read.lean) builds a public family fixing the entire record of
   k displacements. Its log size is at most n = (D+c+2)k+1.
4. Let B be the nonempty set of rows in A passing the first tuple.
   Choose a successful tuple of smallest radius about the **right**
   endpoint on B. A row passing both tuples lies on a first trace T
   fixing the left record. Translation invariance forces T ⊆ B.
   The second tuple still succeeds on this row and no smaller radius
   works on T. Thus a trace inside T fixes the right record as well.
   The public family includes the second families for **every** T.
   Its log size is at most 2n. Neither tuple, B, nor the times are sent.
5. On the last trace both records give all k heights relative to
   opposite endpoints. A finite nonempty set in a real vector space has
   no nonzero translation period, so the displacement is fixed.
   The abstract proof in [Certificate](Certificate.lean) uses the
   alignment property, which also covers the geometric cases.
   If no first witness exists, the lower-order protocol handles the
   entire interval and the constant function suffices.

One elimination costs at most (d+1)(6k²d+1+2n). With the same d across
levels, [Scale](Scale.lean) obtains one new power of d per height.
This avoids an intermediate protocol for a known alphabet.

## Passing to arbitrary input sets

[Uniform](Uniform.lean) uses finite representatives. Alice's strategy in
a fixed bounded-depth increment tree has only finitely many possibilities.
In the dictionary case her vector of predicate answers suffices. On
these representative rows, Bob keeps one column for each equality
partition of the outputs. The representative value identifies a class
of rows, so he can restore the original value using his own column.
The finite theorem applies to the representative rectangle with the
same budget. This step permits infinitely many distinct private outputs.
