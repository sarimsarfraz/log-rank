# A common tangent for named fields

The theorem `LogRank.TangentQuantum.quantum` in `Main.lean` supplies one choice of absolute constants for `Tangent` and `Rotations`. The full claims are in `Spec.lean`. They use finite real matrices and expectations under a law that may have zero masses. `Estimates` packages all eight conclusions for one matrix acting on labels. The action on each field coordinate uses this same matrix.

## Spectral construction

Let s denote m copies of the unit program p. Let t have two additional copies of p. The two extra registers allow a fixed operator to decode a named field tensored with s, or a pair of named fields tensored with s. In particular, one can decode the mark u tensored with s.

* `Axes` and `Bessel` normalize the positive second-moment eigenvectors into orthonormal functions on labels. Zero eigenvalues give zero functions.
* `CrossEntropy`, `Coupling`, `Conditional` and `Score` use a joint law on the axes of t and s. Its weights are sums of squares of the coefficients of a mark coordinate multiplied by an s coordinate. The column sums recover the spectrum of s. Conditional subadditivity controls the expected logarithm of the relative eigenvalue ratio. The norm of the decoding operator bounds the negative tail.
* `Mesh` and `Bands` select one of 125 shifts of two disjoint families of spectral intervals. The proof uses real matrices and a finite set of occupied intervals. No lower cutoff on the positive eigenvalues is needed.
* `Mask`, `Bridge` and `Kernel` turn the selected transitions into a matrix on labels. Its entries include the input probability. In `Self` the normalized diagonal pairing is 1000 times the selected joint mass. `Raw` uses the operator bound of the masked transition matrix and Bessel's inequality to handle every input field.

## Coherent realization and compression

`Energy`, `Realize`, `CoherentAction` and `Naming` give a single-copy contraction of an operator on a program register. Both its ordinary norm and its norm with the mark index moved to the input side are controlled. The second norm includes the factor given by the square root of the mark dimension.

`Three`, `Filler`, `Rare`, `Coherent`, `Register` and `Diffuse` reduce compression to the comparison of joint and independent states in `TangentStates`. The resulting estimates have no dimension loss from the tensor power itself. `Partial`, `Sylvester` and `Filter` give a separate matrix argument for controlling the partial trace. In particular, `Program.marginal` gives a contraction on the original output space. `Program.rank` gives a low-dimensional subspace. `Scaled`, `Transport`, `Size` and `Rotations` apply these bounds to arbitrary programmed rotations.

## Growth and the two product estimates

* `Projection`, `Form` and `Expansion` express a test pairing by projections onto the two matched families. Their summed squared norms are bounded in expectation. For decoded fields the left projection bound holds separately at each supported label.
* `Pencil` and `PencilTail` use the covariance with its allowed trace error and the operator theorem of `ScaleCuts`. Off an exceptional set a compressed test contracts against the mark with bounded norm. `Weighted` and `Pairing` put a test and its product with a named field into the same formula. `Relative` applies this to a compressed approximation of the output itself.
* `TwoSlots`, `Remainder` and `Leibniz` center both inputs at the output label. The centered bilinear remainder uses two perpendicular program slots. A term in the binomial expansion of a positive semidefinite Gram matrix gives the inverse square root of a binomial coefficient. The remaining error is controlled by the action on a constant, whose approximating subspace has dimension zero.
* `Insertion`, `Difference`, `DualSlot`, `Good` and `Dual` prove the dual commutation estimate. For a named field a and each y, a fixed linear map sends p(x) to a(y) − a(x) and annihilates p(y). Its adjoint gives one perpendicular slot. Average over the m possible positions and tensor with one additional vector p on both sides of the pairing. That last factor restores the exact power of the program inner product, even when it is zero. Orthogonality gives a loss proportional to the reciprocal square root of m. Both terms use one exceptional set.

`Budget`, `Threshold`, `TailBudget`, `Gains` and `Prepare` verify the quantitative hypotheses. The internal compression price is independent of the external test norm and of the covariance error exponent. `Assemble` applies all the estimates to the same selected bands. The proof establishes the claims in `Spec` via these finite constructions. It does not require a separate Fourier representation of the tangent.
