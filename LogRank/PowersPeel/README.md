# Rank reductions on either side

The theorem statements in `Spec.lean` use the actual rank of a
submatrix after any injective real encoding of its two Boolean
values. The public rectangle predicate `Fractional.On f S T B`
means that some B-bit deterministic protocol agrees with f on
S × T. Its lemma `On.protocol` gives a protocol on the two subtypes.

The checked results in `LogRank.PowersPeel` are

* `direct : Direct`, a protocol of cost rank + 1
* `peel : Peel`, a one-stage cost at most B + 20(1 + A + log(2R))
* `iterate : Iterate`, a total cost at most
  B + 100(1 + A + log(2R))(1 + log(2R))

Here B is the terminal cost, A is minus the logarithm of a lower
bound on the fraction deleted, and R is a positive upper bound on
rank. The one-stage theorem takes continuations at rank ≤ R/2.
The iterated theorem uses the local choice hypothesis only at
ranks at least two.

The compression proof takes representatives as subsets, preserving
all submatrix hypotheses. At most 2ᴿ rows and columns remain.
Every deletion reduces the remaining area by a factor at most
1 − exp(−A). After ceil((2R + 1) exp(A)) deletions this would
leave area below one. A pair of deletion labels specifies a public
cell. In the inductive construction the first deleted set gets
label zero on its side and all remaining labels on that side are
incremented. Every zero-label cell lies in a known rectangle.
The same construction works for the other side by transposition.
This avoids a separate protocol round for each deletion.
