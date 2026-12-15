# Information in the measured label blocks

`LogRank.PPT.Measure.information` in `LogRank.PPTMeasure.Main` proves the proposition `LogRank.PPT.Block.Information`. The hypotheses are strict positivity of the two families of label probabilities and the joint matrix, and the prescribed diagonal label blocks. Individual measured weights may vanish.

Fix a block column $A$ of the powered matrix $G^z$ at $\Re z=1/2$. For label $x$ the column Gram matrix is $\mu_x\operatorname{diag}(p_x)$. The weights $q_{xy}$ are squared Frobenius norms of its row blocks. `Columns.weights` is available as `LogRank.PPT.Measure.weights` after importing `LogRank.PPTMeasure.Columns`.

For $0\le\Re a\le1/2$ the analytic comparison is
$$
F(a)=\operatorname{tr}(D(a) A^* Z(a) G^a A).
$$
Here $D(a)$ has diagonal entries $p_x(k)^{-a}$ and $Z(a)$ multiplies the rows of label $y$ by $(q_{xy}/(\mu_x\mu_y))^a$. For zero measured weight the multiplier is identically zero. The corresponding entries of $A$ also vanish, so $A^*Z(0)=A^*$.

`Density` and `Diagonals` give the scalar and matrix derivatives. On the left edge, the reference power and $G^a$ are unitary and the observed diagonal is contractive. On the right edge, `Frame` and `Rows` compute the squared Frobenius norms of $A D(a)^*A^*$ and $Z(a)G^a$ as $\mu_x^2$ and one. Cauchy–Schwarz in `Interpolation` gives $|F|\le\mu_x$ on both edges with equality at zero.

`Derivative` applies the half-strip boundary derivative theorem to $F-\mu_x$. In `Terms` the sum over labels of the real parts of the derivatives is the information plus the average conditional entropy minus the joint entropy. Its nonpositivity proves the result.

A focused build of `LogRank.PPTMeasure.Main` and a local audit checked all nine modules, covering 86 declarations including 75 theorems and generated proof declarations. The only dependencies on foundational principles are `propext`, `Classical.choice` and `Quot.sound`.
