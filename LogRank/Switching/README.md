# Switching cylinders and polynomial graphs

Import `LogRank.Switching.Main` for the complete result. The declarations
live in `LogRank.Switching`. The main theorem `switching` states seven
equivalences. They do **not** settle the unrestricted log-rank conjecture.

## What is equivalent

[Spec.lean](Spec.lean) defines the Boolean matrix rank over the reals,
the unrestricted conjecture, the paths and the communication benchmarks.
The Boolean endpoint is announced to both parties. The increments may be
computed privately by Bob. Path membership is tested at time zero and at
every discrete prefix, with no claim concerning interpolation of a jump.

| Theorem | Problem equivalent to the unrestricted 0,1 log-rank conjecture |
|---|---|
| `sign_iff` | The same conjecture for ±1 entries |
| `cheap_iff` | Two cylinders with arbitrary step cost `c` and polynomial cost in `ceil(log₂(2+m)) + c` |
| `cylinders_iff` | Two cylinders with one-bit steps and possibly input-dependent active cylinder |
| `restricted_iff` | Public active cylinder, one coordinate per step, and at most √m first-coordinate writes |
| `scheduled_iff` | Fully prescribed sequence of axes and active cylinders for every number of columns |
| `cubic_iff` | The cubic graph `p³ + zv + w = 0` with public binary selector `z` |
| `quadrics_iff` | The graph `p² + zv + w = 0, t = z²` with public binary selector `z` |

At the restricted level every increment is a public Boolean test by Alice
times a private scalar of Bob. The test may be constant, a column of the
target matrix or the conjunction of two columns. The scheduled version
uses a column on the first coordinate and a pairwise conjunction on the
auxiliary coordinates. The graph variants permit simultaneous changes of
several coordinates using a single communicated bit.

## Proof and quantitative details

[Basic.lean](Basic.lean) decomposes a rank-`r` matrix into `r` separated
terms whose left factors are original columns. [Compile.lean](Compile.lean)
stores the last change in the desired polynomial of the first coordinate.
The inactive register is one update behind, so adding the last change and
the next change prepares it while the other register stays correct.

[Square.lean](Square.lean) proves `exact_path`. At stage `i`, beginning at
one, the square difference uses `i` terms. Together with the previous
difference the preparation takes `2i-1` positions, followed by one
first-coordinate write. The path has exactly `r²+r` positions and exactly
`r` such writes. [Schedule.lean](Schedule.lean) fixes the whole schedule
independently of the entries. The active register starts at `u` and
alternates after each first-coordinate write. The rank-zero path is empty.

[Cube.lean](Cube.lean) uses `(p+g)³-p³ = 3g p (p+g) + g³` to obtain a
cubic preparation with at most `r³+r` positions. [Graphs.lean](Graphs.lean)
renders the two registers as `-w` and `-(v+w)`. The selector is public.
The same one-bit increment suffices after this coordinate change.

[Rank.lean](Rank.lean) and [Cost.lean](Cost.lean) prove the reverse
implications. A coordinate after `m` private `c`-bit increments from zero
has rank at most `2^c * m`. Pure one-coordinate separated updates admit
the sharper bound by the number of writes to that coordinate. In
particular, `Restricted.rank_le` proves `(rank f)² ≤ m`. Polynomial
changes of length preserve the exponent in a polylogarithmic bound.
The 0,1 and ±1 conventions cost at most one additional rank each way.

## Geometry

[Lines.lean](Lines.lean) uses finite differences to prove every affine
line on any of the three sets has constant first coordinate.
[Straighten.lean](Straighten.lean) and [Smooth.lean](Smooth.lean) give
global smooth polynomial involutions carrying the graphs to coordinate
planes. Algebraic irreducibility is stated for real zero sets of arbitrary
families of multivariate polynomials. Any two points of a graph can be
joined by a polynomial curve. Restriction to that curve proves that the
vanishing ideal is prime, ruling out a cover by two proper algebraic subsets.

These results develop the campaign's `lower/switching-cylinders.md`.

## Positive cases

[Chords.lean](Chords.lean) proves `unique_chord_protocol`. When each
nonzero difference determines its endpoints, two witnesses suffice
for alignment. Each path may be translated by an input-dependent vector
to lie in such a set, which may vary with Bob's input. The private
displacement protocol costs `8192 d³` bits for `d = ceil(log₂(2+m)) + c`.
[Convex.lean](Convex.lean) proves this on any strictly convex or strictly
concave graph in the plane, without algebraicity or smoothness.

[Runs.lean](Runs.lean) proves `single_cylinder` at cost `8192 d³` by
discarding the free coordinate. The theorem `runs_protocol` costs at most
`N(8192 d³+d)` for N runs. Consecutive runs may share a boundary or be
separated by one transition. All boundaries and cylinder choices may
depend on Bob's input. Bob masks increments outside a run and can name
each crossing in the extra cost per run. `runs_endpoint` adds one bit
for a common Boolean output.
