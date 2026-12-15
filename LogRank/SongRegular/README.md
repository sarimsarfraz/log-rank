# Regularization by an adaptive ellipsoid

The entry points are `LogRank.SongZhang.regularize` and `LogRank.SongZhang.regularization`. They give the likelihood and variance conclusions of [Song–Zhang, Lemma 3.2](https://hexagonmath.org/pdf/2612.01226v1) by a different argument. The auxiliary rows in this proof belong to the ambient integer grid. There is no need to compute a lattice basis, choose a determinant-maximizing law, or track positive eigenvalues as the dimension changes.

For \(n\ge50\), let \(p_0\) be any law on a finite set and let \(a_x\in\{-1,0,1\}^d\), \(d\le n+1\). For every \(0<V\le 2n\) there is a law \(p\) with
\[
 p(x)\le \exp\bigl(32(n/V)\log(2n)\bigr)p_0(x).
\]
Every family \(u_x\) of linear images of \(a_x\) on the support of \(p\) with \(\mathbb E_p[u_xu_x^\top]=I\) obeys
\[
 \mathbb E_p[(u_x^\top F u_x-\operatorname{tr}F)^2]
 \le 4V\lVert F\rVert_{\mathrm{HS}}^2.
\]
This includes nonsymmetric real \(F\). The input rows can have arbitrary rank, and the reference law can have zeros.

## The variational problem

Set \(N=2n\), \(\delta=1/(100N)\), \(\varepsilon=\delta^3\). Write \(A_p=\mathbb E_p[a_xa_x^\top]\) and \(B=A_p+\varepsilon R\). The positive definite matrix \(R\) must satisfy two conditions.

* Every active row \(a_x\), meaning \(p(x)>0\), satisfies \(a_xa_x^\top\preceq R\).
* The grid vectors \(v\in\{-1,0,1\}^d\) satisfying \(vv^\top\preceq4R\) span the full ambient space.

Minimize \(V D(p\Vert p_0)+\log\det B\) within \(1/20\) of its infimum over such pairs with \(p\ll p_0\). This is possible since \(R=NI,p=p_0\) is feasible with objective at most \(d\). Conversely an integer basis drawn from the second condition gives a Gram determinant at least one and Gram matrix at most \(4NR\). Thus \(\log\det B\ge d(\log\varepsilon-\log(4N))\).

Optimize exactly over laws on the chosen support with \(R\) fixed. The supporting affine functional from `PowersRegular` gives a law with precisely that support. In coordinates \(TBT^\top=I\),
\[
 V\log(p(x)/p_0(x))+\lVert T a_x\rVert^2
 = V D(p\Vert p_0)+\mathbb E_p\lVert T a_x\rVert^2.
\]
The expectation is at most \(d\), which gives the stated pointwise bound. If \(q\ll p\) and \(R\) changes to \(S\succ0\), the objective increases by at most
\[
 V D(q\Vert p)+\varepsilon\operatorname{tr}(T(S-R)T^\top).
\]
This follows from the same affine functional and the upper bound \(\log\det C\le\operatorname{tr}(C-I)\).

## Excluding directions with too little variance

Take an independent spanning subset of the inner grid vectors \(vv^\top\preceq R\) and extend to a basis from the outer grid. Let \(U\) preserve the inner span and kill all additional basis vectors. Suppose \(w\) in the image of \(U^\top\) satisfies \(w^\top R w=1\) and \(w^\top A_p w<4\varepsilon\). Pass to the law \(q\) conditioned on \((a_x^\top w)^2\le\delta/4\). The removed mass is at most \(16\delta^2\), so \(D(q\Vert p)\le32\delta^2\). Use the new correction
\[
 S=(1+\delta)R-\tfrac12(Rw)(Rw)^\top.
\]

Since \(S\succeq R/2\), inner vectors stay in the outer grid. Additional basis vectors have zero inner product with \(w\), hence stay in the outer grid as well. For the surviving active rows, decompose an arbitrary \(z\) as \(z'=z-cw\) plus \(cw\), where \(c=z^\top Rw\). Weighted Cauchy–Schwarz gives
\[
 (a_x^\top z)^2\le(1+\delta)(z^\top Rz-c^2)+(1+1/\delta)c^2\,\delta/4
 \le z^\top S z.
\]
The new pair is feasible even when the active rank drops.

The identity \(\langle TBw,TRw\rangle=1\) and \(\lVert TBw\rVert^2\le5\varepsilon\) force \(\varepsilon\lVert TRw\rVert^2\ge1/5\). The trace correction in the objective is at most \(\delta d-1/10\le-9/100\), and the entropy increase is at most \(32 V\delta^2\). This contradicts near-minimality. Consequently \(4\varepsilon R\preceq A_p\) on the image of \(U^\top\).

## Finite perturbations

For \(f\) of zero mean choose \(t>0\) small enough that \(q_\pm(x)=p(x)(1\pm t f(x))\) are positive on the support. Put \(H=T\mathbb E_p[f a_xa_x^\top]T^\top\). The entropy costs are at most \(t^2\mathbb E_p[f^2]\). The finite variation inequalities for \(I\pm tH\) and the inequality
\[
 \log\det(I+tH)+\log\det(I-tH)\le -t^2\operatorname{tr}(H^2)
\]
give \(\lVert H\rVert_{\mathrm{HS}}^2\le 2V\mathbb E_p[f^2]\). The determinant inequality is the trace tangent applied to the two positive definite matrices.

If \(u_x=L a_x\) on the support, then \(u_x=J T a_x\) for \(J=LUBT^\top\). The directional bound above gives \(JJ^\top\preceq(5/4)I\). Thus the signed moment of the white coordinates is \(J H J^\top\), with squared Hilbert–Schmidt norm at most \((5/4)^2\lVert H\rVert_{\mathrm{HS}}^2\). Finally take \(f=u_x^\top F u_x-\operatorname{tr}F\) and apply Cauchy–Schwarz.

