# Representing a marked record by one deterministic test

The observed record contains an output label and a graph of marked
positions with their input labels. The noise outside this graph is
unobserved. We must recover the same coefficient test simultaneously
for every group element and every value of the finite sign probes.

* [Prediction](Prediction.lean) takes two independent draws conditional
  on a shared record. A minimum over a finite set of representatives
  achieves error at most the average error of this resampling.
* [Comparison](Comparison.lean) replaces the second draw by one sharing
  just the marked input coordinates. The comparison explicitly separates
  labels of low conditional probability. The bound for those labels
  uses the size of the list for the observed graph.
* [Outside](Outside.lean) and [Adjoin](Adjoin.lean) append the other
  draw's unmarked input sum. The two enlarged totals agree. Successful
  complement decoding at this total identifies the two enlarged
  remainders. Too many marks, bad products, unsuccessful decoding and
  unsupported tests are accounted for separately.
* [Extension](Extension.lean) proves that appending a valid character
  on unobserved slots preserves the tested scalar. On the accepted event
  the two scalars therefore agree exactly, by a finite product identity.
* [Estimate](Estimate.lean) bounds the error. [Uniform](Uniform.lean)
  transports the same choice of representative to every output slot
  by a permutation, giving the localization needed for multiplication
  of two records.

In particular no independence of an adaptive set of unmarked entries
is assumed. The change to a fixed observation fiber bears that cost.
