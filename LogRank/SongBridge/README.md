# From prepared rectangles to protocols

The theorem `LogRank.SongZhang.bridge` derives `Powers.CubeRoot`
from `Regularization` and `Gram.Rectangles`. Its companion
`bridge_arbitrary` applies to every injective real encoding of
the two Boolean values. The bound is a universal constant times
r^(1/3) log(2r)^7, with r the ordinary rank of the encoded matrix.
These are implications. The supplied regularization and rectangle
theorems are separate inputs.

## Coordinates

`Singular` constructs a reduced singular value decomposition by
diagonalizing the right Gram matrix. Its columns with zero eigenvalue
are in the kernel of the weighted matrix and drop out exactly.

`Coordinates` first selects spanning sign columns. After regularization,
the positive singular values of the matrix weighted on both sides by
square roots of probabilities have squared sum one. The corresponding
vectors are whitened on each support and give linear combinations of
the spanning columns there. A null point repeats a positive-mass input
so that the sign relation continues to hold on every pair.

`Boxes` removes the null points from the resulting rectangle, preserving
its regularized mass. A pointwise likelihood bound on each margin
transfers the mass estimates back to the original laws.

## Communication

`Strips` converts an arbitrary Boolean encoding to signs at a cost of
at most one additional rank. The rank bounds for the descending
protocol always use the original encoding. For a constant corner
U × W in S × T, a rank factorization of the whole matrix and the
rank product inequality give

    rank(U × T) + rank(S × W) ≤ rank(S × T) + 1.

Thus one large strip has rank at most floor((R+1)/2), where R bounds
the current rank. `PowersPeel.deletion` exchanges the two deletion
labels and runs the lower-rank protocol on the resulting public cell.

`Scale` bounds the cost at each stage. Once R ≥ 3, the quantity
R^(1/3) log(2R)^7 decreases by a factor at most 9/10 at the next
stage. This gives a geometric cost bound with the same seventh
logarithmic power. All bounded ranks use the direct protocol.

The build target is `lake build LogRank.SongBridge`.
`#print axioms LogRank.SongZhang.bridge` and the check for
`bridge_arbitrary` report only `propext`, `Classical.choice`,
and `Quot.sound`.

## The final prediction step

The independent target `lake build LogRank.SongLast` proves
`LogRank.SongZhang.Gram.last`. With current row law p, original row
law μ, original column law ν, and column observation o, the stronger
`last_explicit` gives product mass at least

    exp(−10 − 4 KL(p ‖ μ) − 4 cost(o)).

The assumptions are the exact sign identities, positive dimension d,
absolute continuity of p relative to μ, and a set of p-probability at
least 1/2 on which each row has posterior variance averaging at most
1/(64d). Choose a basis of those rows before selecting an observation.
The sum of their variances averages at most 1/64. Adding the posterior
relative entropy to a suitable multiple of this sum gives one positive
probability outcome with total variance at most 1/4 and divergence
at most 2(1 + cost(o)).

At least 3/4 of its posterior mass lies on columns with total squared
residual strictly below one. The sign on each basis row is constant
there, hence so are all rows under consideration. One of the two sign
classes then has p-mass at least 1/4. The finite Gibbs inequality on
a tilted event transfers both estimates to the original laws.

All eight declarations checked for this step, including `last_explicit`
and `last`, depend only on the three standard Lean axioms. This step
needs the separate prediction argument to supply the variance bounds.

## The zero matrix

The optional extension `LogRank.SongBridge.Total` removes even the
positive-rank condition in `bridge_arbitrary`. If the matrix has rank
zero, expanding along an empty row basis shows that every encoded
entry is zero. Injectivity gives a single Boolean output, hence a
zero-bit protocol. This argument allows empty input types as well.
