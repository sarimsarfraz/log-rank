# Four compatible channels

[Data](Spec.lean) records four positive definite states G, W, V, R
and four families of rectangular matrices. The channels send G to
W and V and these to R. The two paths agree separately for each
pair of outcomes. No equality between the two dimensions of any
matrix is required.

| Proof | Role |
| --- | --- |
| [Channel](Channel.lean) and [Entry](Entry.lean) | Trace identities and matrix entries on the strip |
| [Derivative](Derivative.lean) | The summed diagonal has value one at zero and real derivative −Δ, where Δ = H(W) + H(V) − H(G) − H(R) |
| [Isometry](Isometry.lean) and [Edges](Edges.lean) | Unit sum of squared norms for each array on its boundary |
| [Trace](Trace.lean) and [Errors](Errors.lean) | Cauchy–Schwarz bounds with the correct ordering of the two outcomes on each edge |
| [Gap](Gap.lean) | Nonnegativity of Δ |
| [Main](Main.lean) | A strip certificate of derivative at least −Δ/s − s/2 for every s > 0 |

The [analytic argument](../PPTDual/Analytic.lean) compares the
real score at zero to the mean reference score at z and its complex
conjugate. The sign is fixed by the [definition of a certificate](../PPTDual/Spec.lean).
If this signed excess is at least c on the entire right edge then
c ≤ Δ/s + s/2. The same certificate also admits
[simultaneous use](../PPTTable/README.md) with other tests.
