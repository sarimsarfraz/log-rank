# Stored pieces for finite groups

Import `LogRank.GroupClosure.Repartition`. The namespace is
`LogRank.GroupClosure`. The argument takes a sequence of finite
character tables and probability weights as input. It separates the
combinatorics of repartitioning from the choice of tests that produces
new pairs of labels.

## Events and certificates

* `Model` specifies the sequence, including the image bound and the
  no-fold hypothesis. `U` is a fixed ultrafilter extending the cofinite
  filter. `Large` means a common positive lower bound on mass eventually
  along `U`. Each coordinate type is finite and fixed for one experiment.
* `Valid` records a certificate of the label using a bounded number of
  auxiliary labels. The certificate preserves the **full product of
  ordinary characters**. `Essential` rules out agreement with a predictor
  omitting the coordinate on every large subevent.
* `capacity_theorem` applies the short-list theorem and the parent theorem
  to a normalized law of successful completions. This gives at most
  6400 d² essential coordinates, uniformly over the experiment and its
  certificate parameters. `maximize` attains the largest possible count.
  `copy_family` realizes independent copies without losing essentiality.

## The two uses of maximality

A piece has a certified label on an essential coordinate set. The set
is a union of vertices. Each vertex is a nonempty subset carrying its own
supported label. On an admissible subgroup the piece's normalized character
is the product of the normalized characters of its vertices. Admissibility
means the base-two log index is eventually bounded by a fixed multiple of
the image budget. Finite intersections and kernels of fixed supported
labels are admissible.

1. For a disjoint pair of pieces, two replacement labels preserving the
   full product can be described on a further large event using at most
   the maximal number of coordinates each. The old product and one old
   label recover the other except on a rare set by `decoder`. The corner
   estimate in `certified_pair` controls rare sets despite conditioning.
   Thus the replacements cannot jointly omit any old coordinate.
   `Piece.forced_partition` concludes by cardinality.
2. Before any replacements, `maximize_partition` maximizes the number of
   vertices over all layouts on all large subevents of the independent
   copies. If a replacement splits a vertex, `PairEquation.freeze`
   resamples the complement, fixes a successful sample, and kills the
   frozen labels by intersecting their kernels. This gives a factorization
   that would increase the number of vertices. Thus the replacements
   respect vertices. Freezing outside each replacement separately then
   proves its storage identity in `PairEquation.store_both`.

The theorem `repartition` combines these steps. The two agreements in
its conclusion preserve any tests on the actual replacement labels.
`Piece.unique` gives agreement on a further large event for stored labels
on the same edge. The normalization by degree is harmless there because
full image preserves character energy. The proof never needs vertex
representations to restrict irreducibly. Tests may use feature isometries
into the tensor of vertex spaces.
