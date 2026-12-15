# Tensor ranks

[Spec](Spec.lean) defines the degree-m matrix by multiplying entries of
a single row at an ordered tuple of m columns, allowing repetitions.
Its real rank is the dimension spanned by the m-fold row powers.
The parameter used for communication is the smaller rank on the two
sides.

[Basic](Basic.lean) proves monotonicity under submatrices and the
original rank lower bound at positive degree. [Copies](Copies.lean)
transfers [regularization](../PowersRegular/README.md) to the states
used in the [entropy proof](../PowersBlocks/README.md). A single
ensemble works at all degrees, and its density matrices have rank
bounded by the corresponding tensor ranks.
