# Projective packing from partial-transpose tests

Import `LogRank.PPTPacking.Main`. All statements below are in
`LogRank.PPT.Packing`. Natural logarithms measure information. The
communication and parity protocols use whole bits.

## Statements

* `packing` bounds the size of a finite family of real unit vectors with
  squared projective distances
  \(d(x,y)^2=1-\langle u_x,u_y\rangle^2\ge 1/A^2\) for distinct labels,
  where \(A\ge1\). With \(r\) coordinates and a local secant parameter
  \(\gamma>0\), it proves
  \[
    \log |X|\le 2^{26}\,
       \frac{\log(2A)\log^2(2r)}{(\log 2)\gamma^2}.
  \]
* `packing_of_interpolation` gives a simpler sufficient condition. A
  Hermitian matrix \(T\) and its partial transpose must be contractions,
  and the expectations of \(T\) against
  \(u_xu_x^\top\otimes u_yu_y^\top\) must equal
  \(\gamma\langle u_x,u_y\rangle^2\) on the family. This is an
  interpolation problem on the specified labels.
* `protocol` and `protocol_of_interpolation` apply respectively to
  the local secant or full interpolation hypothesis for a sample of
  \(r\) columns distinguishing all distinct rows of a Boolean table.
  Each mark is the sampled sign row divided by \(\sqrt r\) for
  \(r>0\). The conclusions give a one-way exact code, a common-output
  deterministic protocol, and a monochromatic rectangle under every
  joint law. Including the last bit, the upper bound is
  \[
    3 + 2^{27}\,\frac{\log^3(2+2r)}{(\log 2)^2\gamma^2}.
  \]
  `sample` and `rank_protocol` allow \(r\) equal to the real rank under
  any injective encoding of the two answers. The distinguishing sample
  then always exists. A useful interpolation parameter on such a sample
  is an additional hypothesis.
* `of_compression` verifies interpolation from a fourth-order tensor
  reproducing the inner products of the tensor squares. `of_fourth`
  treats a symmetric fourth moment with a norm bound after centering.
  `Represents.rows` and `Represents.protocol` use an isotropic real
  sign representation. Separation follows from the fourth moment
  even when the column law has zero weights.
* `xor_bound` applies to all finite abelian groups of exponent dividing
  two. If the support has size \(r\) and every nonzero character has at
  most \(\kappa\) ordered representations as a sum of two support elements,
  with \(\kappa\ge1\), the parity depth is at most
  \(1 + 2^{28}\kappa^2\log^3(2+2r)/(\log 2)^2\).
  The theorem also gives a one-way code, common-output communication
  and a joint-law rectangle. `translated_patterns` selects the parity
  characters in advance.

## Proof

`Polarization` encodes \((u_xu_x^\top-cc^\top)/(4R)\) as the signed
difference of the diagonal blocks of one density matrix whenever
\(d(x,c)\le R\). The sign of \(u_x\) is aligned with \(c\) first. This
changes neither the projector nor its distances. `Lift` attaches the
product of the two block signs to the test and verifies both contraction
bounds. With these encodings the two-register secant scales by
\(1/(16R^2)\).

`Local` uses the product-information coupling. An \(R/4\)-separated set
in the ball has a uniform self-coupling with off-diagonal mass at most
\(1/16\). The information lower bound then controls the logarithm of the
size of this separated set with a bound independent of \(R\). `Cover`
chooses a maximal separated set and covers the input by balls of radius
\(R/4\), each having diameter at most \(R/2\). Repeating until diameter
is below the positive separation gives the claimed count. A new test
may be chosen for each separated subset at each scale.

For the Fourier application, `Walsh` identifies the centered fourth
moment exactly as the matrix grouping ordered pairs by equal nonzero
sums. `Fibers` bounds its norm by the largest such multiplicity.
`Batch` doubles the number of distinguished translates for each newly
selected character. This yields the parity tree directly from the
count of distinct translates.
