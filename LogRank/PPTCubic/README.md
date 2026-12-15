# Projective packing from a cubic inverse

Import `LogRank.PPTCubic.Main`. The main theorems are in
`LogRank.PPT.Cubic`. They use the weighted reflection theorem from
`LogRank.PPTWeighted.Main` and the notation of `LogRank.PPTPacking`.

## Results

Let \(u_x\) be real unit vectors in \(r\) coordinates, with distinct
projectors. Suppose a Hermitian tensor \(T\) on the coordinate square
is invariant under partial transpose and exchange of the middle two
indices. It must fix each square \(u_x\otimes u_x\). Write
\(D_x w=T(u_x\otimes w)\). The directional hypothesis is
\(\|D_x\|\le B\) for every label, with \(B>0\). Then `packing` proves
\[
   \log |X|\le 2^{33} B^2\log^2(1+r).
\]
The result applies to indefinite witnesses. No minimum positive angle
is required.

For a Boolean table write its signs as
\(\langle u_x,v_y\rangle\in\{-1,1\}\), with
\(\mathbb E_y v_y v_y^\top=I\) under a prescribed column law. Suppose
\(\kappa\ge1\) and
\[
   \mathbb E_y(v_y^\top A v_y-\operatorname{tr} A)^2
   \le \kappa \|A\|_F^2
\]
for every real coefficient matrix. Then `communication` supplies an
exact one-way code, a deterministic protocol of at most \(1+2L\) bits
including the receiver's answer, and a monochromatic rectangle of
mass at least \(2^{-(1+2L)}\) under every joint law, where
\[
   L=1+2^{35}\kappa\,\frac{\log^2(1+r)}{\log 2}.
\]
The underlying count of distinct rows is at most \(2^L\).
The theorem permits zero column weights. The size of \(\kappa\) is an
instance-dependent hypothesis.

For a finite abelian group with \(x+x=0\) and a Boolean function, take
\(r\) equal to the size of its Fourier support. Theorem
`walsh_variance` identifies the variance bound exactly with the upper
bound \(\kappa\) on the number of ordered representations of each
nonzero character as a sum of two support characters. Then
`xor_bound` supplies at most \(L\) Fourier characters, chosen in advance,
whose answers determine the function. It also gives a parity tree of
depth at most \(L\), and the same communication and rectangle bounds as
above for the addition matrix. A polynomial logarithmic estimate in
the sparsity alone does not follow without controlling the multiplicities.

## Why no factor for the number of scales is needed

Write \(d^2=1-\langle u,v\rangle^2\). For the first separated set,
`Charge` and `Separated.large` use the test \(T\) on the actual pure
states. Its independent score is the squared inner product. The
directional cost on the first register is at most \(B\) for every
possible second-register state, including correlated choices.

Inside a ball of radius \(R\le1/2\) around a label \(c\), pass to slopes
\[
   z_v = v/\langle c,v\rangle - c.
\]
They have length at most \(2R\), and
\(d(v,w)^2\le\|z_v-z_w\|^2\). The central calculation in
`Inverse.inverse_slope` is the exact identity
\[
       D_c^*(z_v\otimes z_v)=z_v.
\]
Indeed \(D_c^*(v\otimes v)=\langle c,v\rangle v\),
the two mixed terms with \(c\) equal
\(\langle c,v\rangle c\), and \(D_c^*(c\otimes c)=c\).
The mixed identities use the index symmetries of \(T\).

Let \(w_v=z_v/(2R)\). In a space with one additional coordinate use
the vector \((1,w_v)/2\), filling the unused probability at the extra
coordinate. On two such registers, `Gate` inserts \(D_c\) and its
adjoint as opposite off-diagonal blocks. This test is Hermitian,
invariant under partial transpose, and has norm at most \(B\).
The resulting score is \(\langle w_x,w_y\rangle/(16R)\).
Consequently the two-sided secant score on an \(R/4\)-separated
set is at least \(1/(1024R)\). The packing cost from weighted
reflection is therefore at most
\(2^{32} B^2 R^2 \log^2(1+r)\). In `Cover`, maximal separated subsets
give a cover by sets of half the diameter. The costs sum geometrically.
Strong induction on each finite subset makes the conclusion independent
of the smallest positive distance.

## From signs to the tensor

Write \(M=\mathbb E_y v_y^{\otimes4}\), viewed as a square matrix,
\(\Omega=\operatorname{vec} I\), \(K=M-\Omega\Omega^\top\), and let
\(F\) exchange the two coordinates. Then
\[
      T=(I+F-K)/2.
\]
Here \(M(u_x\otimes u_x)=\Omega\) by the sign identity and isotropy.
Hence \(T\) fixes all the required squares. Its three pairing terms
and the fourth moment give the two required index symmetries.
The centered covariance \(K=Z^*Z\) satisfies
\(\|Z\|\le\sqrt\kappa\). The compression of \(K\) by insertion of a fixed
\(u_x\) is exactly \(I-u_xu_x^\top\). It follows that \(Z\) restricted
to the occupied slice is a contraction. This gives
\(\|D_x\|\le2\sqrt\kappa\), and therefore the linear dependence on
\(\kappa\). The proofs are in `Fourth`, `Frame` and `Real`.
