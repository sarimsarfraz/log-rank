# Local sign changes and deterministic communication

The statements in `Spec.lean` correspond to `fourier/quantum-short-moves.md`.
`ShortMoves.antichains` proves `ShortMoveBound` and `ShortMoves.balanced`
gives the private-weight version. For an ambient sign matrix of real
rank at most $R\ge 1$ with entries $L\langle s_p,t_q\rangle$, row moves
of length at most $2A$ and column moves of length at most $2B$, the
bound on deterministic communication in bits is

$$
  10^{20}(1+LAB)(1+\log(2R))^3.
$$

The actual inputs may form a smaller submatrix. Each input owns its
list of moves, and the tests on that list range over all opposite
ambient labels, including move endpoints. The sets of moves flipping
each opposite label must be nonempty and form an antichain after
identifying duplicates. Positive weights with total weight one on
each flipping set are sufficient.

## Proof map

* `Certificate` proves an exact test for a central sign $c$ using the
  mixed difference $D$ divided by two. Either $D_{ij}=2c$, or
  $D_{ij}=-c$ and $D_{i'j}=D_{ij'}=c$. `Covers` projects compatible
  transcripts back to a cover of the centers, retaining the shared
  indices in the three-entry test.
* `Geometry` gives the five-value alphabet for $D$, rank at most $R$,
  and factors of squared norms at most $1+4LAB$.
* `Alphabet` gives a separate finite-alphabet result. For any real
  alphabet $S$ with gaps at least one, a factorization by vectors of
  squared norms at most $G\ge 1$, and rank at most $R\ge 1$, the
  cost of evaluating an entry is at most
  $10^8(1+|S|)^5G(1+\log(2R))^2$ bits. Level-set indicators are
  interpolated and bounded in rank before converting to protocols.
* `Products`, `Moments` and `Kernel` give a finite replacement for the
  Gaussian argument. Pad the dimension $d$ by a zero coordinate.
  Sample a coordinate and an independent sign, and use factors
  $1+c\epsilon u_i$ and $1+c\epsilon v_i$ with $c^2=dt/n$.
  Choose $n$ large enough for nonnegativity and take $n$ copies.
  The pair expectation is $(1+t\langle u,v\rangle/n)^n$. Mixed
  second moments control capping, giving an expectation within
  constant factors of $\exp(t\langle u,v\rangle)$.
* `Tilt` finds a separated dominant value by a repeated maximizer on
  a finite grid of temperatures. `Round`, `Score` and `Clean` turn
  the expectation into a large monochromatic rectangle. They use
  deterministic row and column selection, then discard error-heavy
  rows and remove the supports of a basis of the centered rows.
* `Peel` uses the rank sum inequality for the two strips through a
  monochromatic rectangle and the existing area-deletion protocol.
  `Budget` and `Main` combine the estimates.

## Isotropic specialization

`LogRank.ShortMoves.balanced_of_vectors` derives the balance condition
from a weighted vector identity. `ShortMoves.disagreement` proves that
the squared move distance equals four times the opposite disagreement
probability in an isotropic factorization with $L=\sqrt R$.
`ShortMoves.one_sixth` obtains a bound
$2\cdot 10^{20}R^{1/6}(1+\log(2R))^3$ when those probabilities are at
most $R^{-1/3}$ on both sides and the antichain conditions hold.

These are conditional criteria. Existence of sufficiently short lists
for arbitrary sign matrices remains open.
