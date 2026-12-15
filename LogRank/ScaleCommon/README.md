# A common model for mixed moments

Import `LogRank.ScaleCommon.Main`. The theorem
`LogRank.ScaleCommon.common_model` gives absolute constants
$0 < \alpha \leq 1$ and $C \geq 1$ for the finite-family model in
[Spec.lean](Spec.lean).

Given $n\geq 9$, $K\geq 2$, $H\geq 1$, $0<\delta<1$ and a natural
number $d$, the size hypothesis is

$$
\log K \geq (2+n+d)^{C\log(2+n)}
  \big(\log(2H)+\log(2/\delta)\big)^C.
$$

Take at most $H$ real vector fields on a common finite probability space.
Each field has norm at most one on the support and dimension at most
$(K^\alpha)^n$. There is one new law $\nu$ with
$\nu(x)\leq\exp(K^{1/4})\mu(x)$ and a family of real-coefficient
polynomials in the same finite set of variables, each of total degree
at most $n-3$. For every pair of words of lengths at most $d$, the
rectangular matrix of mixed moments under $\nu$ differs from its
polynomial model by at most $\delta$ in nuclear norm. Words may repeat
labels or be empty.

The polynomial pairing is explicit in [ScaleFock.Spec](../ScaleFock/Spec.lean).
Distinct monomials are orthogonal and the squared norm of a monomial
with exponent vector $e$ is $\prod_i e_i!$. This is the coefficient form
of the holomorphic circular Gaussian moment rule. The
[Gaussian proof](../ScaleGaussian/README.md) identifies this rule
with the full matrix integral under a product law.

## Proof map

- [Inputs](Inputs.lean) and [Schedule](Schedule.lean) set the joint weight
  budget to $4(n+d)^2$ and the initial width to $2H$. The logarithmic
  dependence on $H$ enters through the initial numerical bounds.
- [Family](Family.lean) assigns weight $n-3$ to every field. Two words fit
  the budget because their combined weight is at most $2dn$. A maximizing
  rectangular contraction converts the uniform test estimate into the
  nuclear-norm bound.
- [Main](Main.lean) applies the dimension iteration once to the family,
  before selecting either word. This order gives the simultaneous claim.
