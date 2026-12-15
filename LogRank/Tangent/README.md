# Counting sign rows by the column fourth moment

`LogRank.Tangent.Main` verifies the principal claim of
`lower/tangent-cardinality.md` over a finite real coordinate space.
It uses the existing `SongZhang.White` and `SongZhang.Quadratic` definitions.
For a finite column law with $\mathbb E yy^\top=I$, they express the bound

$$
  \mathbb E(y^\top B y-\operatorname{tr} B)^2 \le L\|B\|_F^2
  \qquad\text{for every real matrix } B.
$$

The law may give zero mass to some columns. The locus consists of
**all** vectors pairing to signs with every column, including zero-mass
columns. If the dimension $r$ is at least two and the locus is nonempty,
`sign_cardinality` proves finiteness, $L\ge 2$, and

$$
  \log(|X|/2) \le 24 L \log^2(2+r/L).
$$

`sign_protocol` gives a deterministic public-output protocol of cost
at most $4 + 48 L\log^2(2+r/L)$ bits. The user of this result supplies
the factorization and the fourth-moment bound. This estimate by itself
does not give a polylogarithmic bound for arbitrary sign matrices.

## The finite Gram argument

All higher powers are represented by matrices on the original labels.
Write $K$ for the Gram matrix of the unit rows. At anchor $z$ let
$a_i=K_{iz}$, $A=aa^\top$ and $B=K-A$. These are the Gram matrices of
the parallel and perpendicular projections, respectively.

1. `Rows.cancel` expands each square $x_ix_i^\top$ into its two
   pure terms and one mixed term. Every linear test killing the row
   squares therefore identifies the mixed term with the negative of
   the perpendicular square. `Rows.growth` applies the upper bound on
   the test and its lower bound on tangents, obtaining
   $B\odot B\succeq (4/L)(A\odot B)$. In `Sign`, the test sends a
   matrix to its centered quadratic evaluations on columns. Isotropy
   gives the exact tangent moment $4\|u\|^2$ for $u\perp x_z$.
2. With $c=4/L$ and $g_n=\sum_{k=0}^n(1+c)^k$, `growth` uses only
   Schur multiplication by positive semidefinite matrices to derive
   $K^{\odot(n+1)}\succeq A^{\odot n}\odot(A+g_n B)$.
   The rank of $A$ is at most one and that of $B$ is at most $r-1$.
3. For any law $p$, write $D=\operatorname{diag}(\sqrt p)$ and
   $G_n=DK^{\odot n}D$. `schur_gain` compares the entropies of $G_n$
   and $G_{n+t}$ via a coupling of their eigenvalues. Scalar Jensen gives
   an upper bound on the increase equal to the log of
   $\operatorname{tr}(G_{n+t}^{\dagger}[K^{\odot t}\odot G_n^2])$.
   Here the dagger sets the inverse to zero on the nullspace.
   `Cloud.block_average` expresses the matrix in brackets as the
   average over anchors of $D(A^{\odot n}\odot K^{\odot t})D$.
4. `ov_rank` bounds the overlap of any positive semidefinite matrix
   below the reference state by its rank. At $t=1$ this gives the
   exact log increment $\log(1+(r-1)/g_n)$ as an upper bound.
   `diagonal_lower` uses scalar Jensen again to recover the entropy
   of the original law in the limit for distinct lines.
5. `Cloud.Growth.lines` supplies the exact series estimate for every
   such configuration. `Series` bounds the sum by splitting at
   $\lceil 3(1+\log(1+(r-1)c))/c\rceil$. The head follows from a
   telescoping log-factorial estimate and the tail is geometric.
   `signedPair` gives the exact antipodal count for the sign locus.

The proof makes no regularity assumption on the row law or on the
nonzero eigenvalues of the states.
