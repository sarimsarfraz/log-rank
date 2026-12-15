# The symmetric square lower bound

The [graded theorem](Main.lean) is unconditional. For real coefficient
arrays X and Y with the same column set, each symmetric in its own
slots and of degree at most n, it gives

    ‖square X (square Y)ᵀ‖_* ≥ 2^(−165 n²) ‖X Yᵀ‖_*².

The two alphabets need not agree. The norm is the nuclear norm and
[square](Graded.lean) is a particular symmetrized product on coefficients.
The conclusion holds also for n = 0 and for zero arrays.

## Proof route

1. [Homogenization](Homogenize.lean) and the [graded reduction](Reduction.lean)
   reduce the claim to a separately symmetric matrix F of bidegree (a,b).
   [The homogeneous estimate](Homogeneous.lean) has coefficient
   2^(−40(a+b)²). The scalar case and the zero matrix are handled
   separately before any normalization.
2. [Duality](../ScaleNuclear/Dual.lean) turns a single appropriately
   bounded matrix into a lower bound. In the [permutation expansion](Average.lean),
   the parallel permutations have a known contribution. Other terms
   may have either sign. [The swap identity](Swap.lean) reduces the task
   to controlling the trace of a square across each pair of cuts.
3. [Weights](Weights.lean) give a positive coefficient to each partial
   partition. The construction uses a [positive offset](Iteration.lean)
   before normalization. A [simultaneous response](Simultaneous.lean)
   and [continuity](ContinuousWeights.lean) allow the [selection](Selection.lean)
   of a single pair of families controlling every cut. The
   [fixed-point theorem](../Brouwer/Main.lean) is proved in this project.
4. [Crossing blocks](Cut.lean) have a total error bounded by the
   [sum of the weight ratios](Loss.lean). The [trace estimate](TraceLower.lean)
   controls the possible negative part. [Summation](Errors.lean) treats
   the two families of crossings together. Finally the homogeneous
   argument removes the normalization.

[The communication reduction](../ScaleBridge/Algebra.lean) uses this
bound in precisely the form required by the comparison of the two models.
