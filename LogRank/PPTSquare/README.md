# The analytic estimate for complex matrices

This is an independent proof of the operator step toward the
[coupling statement](../PPTSpec.lean). It uses two strictly positive
states G and W, possibly on different spaces. The [input data](Spec.lean)
require matrices Dᵢ with ∑ Dᵢ* Dᵢ = I and ∑ Dᵢ G Dᵢ* = W.
The old and new coordinates Zᵦ and Yᵦ intertwine with the Dᵢ and their
adjoints. Both coordinate families have row and column sums of squares I.

For z in the complex plane let

$$
S_i(z)=W^z D_i G^{-z},\qquad R_i(z)=G^z D_i^* W^{-z}.
$$

Form the array with entries tr(G Zₐ* Rᵢ(z) Yᵦ Sⱼ(z)). Sum the diagonal
for F and contract with the entries of the Hermitian test T for g.
[Entrywise calculus](../PPTPower/Analytic.lean) gives boundedness on
the closed strip and differentiability. [Differentiating](Drop.lean)
gives F(0) = 1 and Re F′(0) = b(W,Y) − b(G,Z), where

$$
 b(G,Z)=-\sum_b \operatorname{Re}\operatorname{tr}(Z_b G Z_b^* \log G) - H(G).
$$

The key change to the draft is using G and W in *all* powers.
There is no perturbation from an auxiliary pair of matrices.

| Re z | First array Aᵢₐ | Second array Bᵢₐ | Entry at ia,jb |
| --- | --- | --- | --- |
| 0 | Sᵢ Zₐ √G | Yₐ Sᵢ √G | tr(Aᵢₐ* Bⱼᵦ) |
| 1/2 | Zₐ Gᶻ Dᵢ* | Rᵢ Yₐ Wᶻ | tr(Aⱼₐ* Bᵢᵦ) |

Each array has [total squared norm one](Edges.lean).
The [trace order on the second edge](Trace.lean) contracts against
the ordinary transpose of the partial transpose of T. The first edge
uses T. [Cauchy–Schwarz](../PPTHilbert/Pairing.lean) bounds the
squared change in g when replacing B by A by 2(1−Re F). The new
value is real.

[The resulting comparison](Main.lean) uses the [scalar strip
argument](../PPTStrip/README.md) when b(G,Z)−b(W,Y) ≤ s².
It still requires an upper bound on the symmetric reference scores.
It does not by itself assert a coupling or communication lower bound.
