# Private output from column-constant rectangles

The Lake target `LogRank.BobRank.Main` proves
`LogRank.Ordered.rectangle_protocol : Ordered.RectangleProtocol`.
If the real rank is at most 2^d with d ≥ 1 and every nonempty submatrix
has a column-constant rectangle of area fraction at least 2^(−a), Bob
can compute the answer with at most **102 d (a + d)** bits.
`LogRank.Ordered.Rank.explicit` also works on finite public subsets of
arbitrary ambient types.

* `Rows` applies the rectangle hypothesis to one representative of each
  value in a single column. This bounds the column alphabet by 2^a. On
  a rank-r matrix a column basis distinguishes at most 2^(ar) rows.
* `Columns` considers the matrix of pairwise row differences. For each
  column it selects at most r pairs spanning those differences that
  vanish there. The chosen pairs determine the equality partition.
* `Labels` sends binary labels. A representative column's private output
  determines the actual value by a local lookup on Bob's input.
* `Grid` handles deletion labels on both sides and uses the area
  potential of `PowersPeel`. `Strip` gives a rank drop on a whole strip
  by Sylvester's inequality. The corner can have different values in
  different columns.
* `Main` halves the rank above one at each stage and stops at rank at
  most two.

All 19 local axiom checks reported only standard Lean axioms.
