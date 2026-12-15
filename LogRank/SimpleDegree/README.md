# Degree bounds from abelian subgroups

All logarithms are natural. Write \(d\ge 1\) for the dimension of an ordinary faithful complex unitary representation of a finite group \(S\). The bounds below have the form

\[
  \log |S|\le K\log^2(2d).
\]

Import `LogRank.SimpleDegree.Symplectic` for the full chain. The namespace is `LogRank.SimpleDegree`.

| Theorem | Family | \(K\) |
|---|---|---|
| `sl_order`, `psl_order` | \(\mathrm{SL}_n(q)\), \(\mathrm{PSL}_n(q)\), \(n\ge2\) | 18 |
| `cover_bound` | Central quotients of a group containing \(\mathrm{SL}_n(q)\) of ambient order at most \(q^{m^2}\), \(m\le an\) | \(18a^2\) |
| `sp_order`, `psp_order`, `sp_cover` | \(\mathrm{Sp}_{2n}(q)\) and every central quotient, all \(n\) | 72 |

The field is arbitrary and finite, including characteristic two. The results require neither irreducibility nor simplicity. They supply concrete cases of the order estimate in `LogRank.SimpleOrderSpec`. A theorem covering every nonalternating finite simple group would require further work.

## Orthogonal translates

In `Probe`, let \(H\le G\) be abelian and suppose that \(z\in H\) acts nontrivially. Restricting the representation to \(H\) and using Schur's lemma yields a simultaneous eigenvector \(v\ne0\) moved by \(z\). Given a finite family \((g_i)\), suppose that for every \(i\ne j\) there exist \(t\in G\) and \(h\in H\) with
\[
 t g_i=g_i h,\qquad t g_j=g_j h z .
\]
The translates \(g_i v\) and \(g_j v\) have different eigenvalues for the same unitary operator \(t\), so they are orthogonal. Thus `probe_bound` bounds the family size by \(d\). The elements \(g_i\) need not normalize \(H\), and each pair may use a different test \(t\).

## Special linear groups

Fix \(i\ne j\), set \(T_{ik}(t)=1+t E_{ik}\), and take \(z=T_{ij}(1)\). The transvections in row \(i\) generate an abelian subgroup. The proof only needs \(z\) to survive in the representation.

* In `Column`, replace column \(j\) of the identity matrix by a vector \(w\) with \(w_i=w_j=1\). Two different choices differ at some \(k\notin\{i,j\}\). Taking \(t=(w'_k-w_k)^{-1}\), the test \(T_{ik}(t)\) gives the two right factors \(T_{ik}(t)T_{ij}(t w_k)\) and its product with \(z\). This gives \(q^{n-2}\le d\).
* In `Torus`, the diagonal entries \(a^{-1},a\) at \(i,j\) scale the transvection parameter by \(a^2\). Nonzero squares give distinct translates by the same inverse-difference argument. Squaring has fibers of size at most two, so \(q-1\le2d\).
* In `Size`, for \(n\ge3\) the column estimate gives \(n\log q\le3\log d\) and \(\log q\ge1/2\). For \(n=2\) the torus estimate gives \(q\le(2d)^2\). In either case \(n^2\log q\le18\log^2(2d)\). Counting all ambient matrices bounds the group order.

## Passing to other groups

The chosen transvection is noncentral in \(\mathrm{SL}_n(q)\), so it stays nontrivial under an embedding followed by a central quotient. The theorem `via_sl` also accepts any homomorphism preserving the indicated transvections given the order bound on the target. In `SymplecticBlocks` the embedding \(A\mapsto\mathrm{diag}(A,A^{-\mathsf T})\) handles \(n\ge2\). The rank-one case uses a two-by-two scalar block construction, and the rank-zero group is trivial.

## Dilation and twisted rank-one groups

Import `LogRank.SimpleDegree.TwistedSeparation`. For a finite field \(F\) of order \(q\), take an additive root subgroup \(u:F\to G\). Suppose \(u(x)g_i=g_i u(a_i x)\) with distinct \(a_i\in F\). For \(i\ne j\), use \(t=u((a_j-a_i)^{-1})\). The right factors differ by \(u(1)\), giving `dilation_degree`. In a central quotient, if \(u(1)\) dies and \(u\) is injective, then all \(a_i=1\). There can then be at most one index.

The table records the constants for \(\log |S|\le K\log^2(2d)\).

| Theorem | Hypotheses | \(K\) |
|---|---|---|
| `dilation_order` | \(q-1\) scalings and ambient order at most \(q^m\), including central quotients | \(2m\) |
| `suzuki_order`, `suzuki_cover` | Degree-four Suzuki model over \(q=2^{2m+1}\) and central quotients | 32 |
| `small_ree_order`, `small_ree_cover` | Degree-seven small Ree model and central quotients | 98 |

The proof also establishes `ManySeparated` directly from group multiplication for each nontrivial central quotient. The general `dilation_separation` allows half the nonzero scalings when the target has order at most \(q^{250000}\). The bound follows from \(q\le(2|I|)^2\) and \(\log(2|I|)\ge 1/2\).

The explicit matrices use the following conventions.

* `SuzukiModel` generates a subgroup by the matrices \(U(a,b),D(c),T\) of [Breuillard, Green and Tao, Definition 3.1](https://www.imo.universite-paris-saclay.fr/~emmanuel.breuillard/suzuki.pdf#page=4). For \(\theta(x)=x^{2^{m+1}}\), conjugation scales the parameter of \(U(0,b)\) by \(s(c)=c^2\theta(c)\). The identity \(\theta(s(c))/s(c)=\theta(c)\) proves injectivity.
* `ReeModel` uses [Bäärnhielm, equations (3.1)–(3.6)](https://arxiv.org/pdf/1206.0411#page=4). Conjugation scales the parameter of \(\gamma(x)\) by \(c^{-1}\). The matrix proof only needs characteristic three and the chosen power of Frobenius, so it applies in particular to the standard model over \(q=3^{2m+1}\).

These are direct theorems about the matrix groups generated by the displayed families. No simplicity theorem, order formula, or identification of other presentations with these groups is assumed or proved.
