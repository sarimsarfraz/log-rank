# Regularization of finite integer rows

The entry point is `LogRank.PowersRegular.regularize`. The stronger theorem `full_dimension` retains all \(R\) original coordinates. The matrix adapter `LogRank.PowersRank.adaptRows` preserves an upper bound for the rank of every tensor power at once.

The hypotheses require \(R\ge16\), \(K\ge10^{12}\), entries in \(\{-1,0,1\}\), and more than \(R/2\) independent rows in each set of original mass at least \(\exp(-100K\log R)\). There is no lower bound on individual row probabilities. The output law \(\mu\) has unit vectors \(s_x\) on its support, formed by a common linear transformation and row scalings. For every positive semidefinite test \(F\), its mean is at most \(4\operatorname{tr}(F)/R\). For \(0\preceq F\preceq I\), the upper tail above the mean by \(h>0\) has mass at most \(100\exp(-10^{-8}Kh^2)\).

## Supporting functional

Use \(\eta=R^{-40}\), \(\beta=K/R\) and the regularized second moment \(B_p=\eta I+\sum_x p_x a_xa_x^\top\). Minimize
\[
D(p\Vert p_0)+\beta\log\det B_p
\]
on the closed face of the probability simplex supported by the reference law. Compactness and continuity at zero weights suffice. No derivative at a missing atom is needed.

Choose \(T\) with \(TB_pT^\top=I\) and put \(b_x=Ta_x\). For \(C=TB_qT^\top\), the inequality \(\log\det C\le\operatorname{tr}(C)-R\) gives an affine upper bound on the log determinant. Optimality implies that \(p\) minimizes the resulting affine perturbation of relative entropy. Equality in the finite log-sum inequality therefore identifies \(p\) with the posterior proportional to \(p_0(x)\exp(-\beta\|b_x\|^2)\). Substitution in the original variational inequality gives
\[
\beta(\operatorname{tr}(C)-R-\log\det C)\le D(q\Vert p).
\]

For \(|t|\le1/2\), apply the same matrix inequality with test \(I-tF\). Each eigenvalue \(z\) of \(F\) obeys \(-\log(1-tz)\le tz+2t^2\). Applying the relative entropy inequality to the exponential tilt of \(X_F=b_x^\top F b_x/R\) yields
\[
\mathbb E_p\exp(Kt(X_F-\mathbb E_p X_F))\le \exp(2Kt^2).
\]
Both signs of \(t\) are available. This proves the needed bounds on the mean absolute deviation and the tails by finite sums.

## Retaining every dimension

Let \(G=\log\det B_p - R\log\eta\) denote the gain in log determinant. The eigenvalues \(y\) of the unregularized second moment lie in \([0,R]\). The scalar inequalities
\[
\log(1+y/\eta)\le42\log R,\qquad
\log(1+y/\eta)\le43\log R\cdot\frac{y}{\eta+y}
\]
imply \(G\le43\log R\,\mathbb E_p\|b_x\|^2\). The first bound, also at \(p_0\), gives \(D(p\Vert p_0)\le42K\log R\).

The rows with \(\|b_x\|^2\le2R\) have \(p\)-mass at least \(1/2\). A tilt by \(100K\log R\) times their indicator shows that their reference mass is at least \(\exp(-100K\log R)\). Choose \(w>R/2\) independent rows there and let \(A\) collect them. Their Gram determinant is a positive integer.

For \(M=\eta I+R^{-3}A^\top A\), Sylvester's determinant identity and the Gram estimate give
\[
\log\det M\ge R\log\eta+37w\log R.
\]
The contribution of the selected rows to \(\operatorname{tr}(TMT^\top)\) is bounded by \(2Rw/R^3\le1\). The remaining contribution is at most \(R\). Thus \(\log\det M-\log\det B_p\le1\), so \(G\ge37w\log R-1\). Combining the estimates gives \(\mathbb E_p X_I\ge2/5\). This trace argument keeps all dimensions and avoids the need for an exterior power estimate.

## Normalization

Retain \(X_I\ge1/3\). Its probability is at least \(3/4\), by the absolute deviation bound. Condition on this set and divide each transformed vector by its norm. The normalized test is \(X_F/X_I\). On the retained set its deviation from the ratio of the original means is bounded by three times the sum of the two absolute deviations. The mean shifts downward by at most \(64/\sqrt K\). A union bound for the two scalar tails gives the displayed concentration estimate.

The rank adapter first chooses a column basis. Every restriction to rows retains its rank in that chart. The matrix of transformed row powers factors through the original row powers by row scalings and a tensor power of the common linear map. The density matrix of the repeated states is a weighted Gram matrix, so its rank cannot increase.
