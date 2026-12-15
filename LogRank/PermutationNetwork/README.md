# Fixed networks for even permutations

[Spec](Spec.lean) gives a list of layers. Each layer is a list of
pairwise disjoint subsets of the input type. A local switch may choose
any even permutation supported inside its subset. The topology is fixed
before the permutation is specified. The product convention acts from
right to left.

[The main theorem](../PermutationNetwork.lean), `network_sharp`, uses
exactly 8⌈log₂ n⌉ layers, allowing empty layers. Every block has 5 to 8
points. It applies to every finite input type of size n ≥ 5. Its
weaker corollary `network` directly satisfies the public specification.

## The construction

1. [Pairs](Pairs.lean) pairs all but at most one point. For any k input
   pairs, the 2k images hit at least k output pairs, since at most one
   image lies outside the pairs. Hall's theorem assigns distinct output
   pairs to all input pairs. A switch on each side routes the assigned
   points into the smaller half.
2. [Binary](Binary.lean) recurses in parallel on the two halves. Both
   networks act in the original ambient type, so their switches commute
   across the disjoint halves. The result is a binary network of depth
   2⌈log₂ n⌉, including when n is odd.
3. [Parity](Parity.lean) fixes a single pair once and for all. In each
   binary layer it merges the blocks touching this pair. The merged
   block has at most four points. A transposition of the pair can now
   make each layer even, with the inverse transposition at the start
   of the next layer. No correction remains after the last layer.
4. [Local](Local.lean) groups neighboring blocks starting at the first
   index in one layer and the second in another. An odd action on one
   block is paired with a transposition on its neighbor. Applying the
   induction hypothesis to the inverse permutation puts successive
   corrections on alternating sides of the product. This doubles the
   number of layers. Each local permutation now has even sign.
5. [Pack](Pack.lean) combines small blocks until their union has five
   to eight points. A leftover set of at most four points is padded
   to five and given its own layer. This is the last doubling.

[Run](Run.lean) proves the common lemmas on supports, disjoint products,
and inversion. No search for a network is performed by a computation
oracle.

## Verification

The build target is `lake build LogRank.PermutationNetwork`.
Checks with `#print axioms` on the matching, routing, parity, packing
and final theorems reported only `propext`, `Classical.choice`, and
`Quot.sound`. The theorem covers the discrete network construction.
A bound on ranks of lifted representations requires further arguments.
