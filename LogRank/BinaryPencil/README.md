# Binary pencils and quadratic phases

The definitions are in `Spec.lean`, `DegreeSpec.lean`, `OptimalSpec.lean` and `CollisionSpec.lean`. Import `LogRank.BinaryPencil.Main` for the proofs in the namespace `LogRank.BinaryPencil`.

The starting point is the campaign note *Compressing finite-field matrix pencils and a quadratic-phase barrier*. Matrix ranks in a pencil are over \(\mathbf F_2\). The communication matrix has real entries.

## The Boolean result

Let \(A(z)\) be a binary matrix with quadratic dependence on \(k\) binary variables and rank at most \(s\) at each point. The row and column embeddings \(u(x)\) and \(v(y)\) are arbitrary. Include private quadratic offsets \(p_x(z),q_y(z)\). Suppose an injective encoding of a Boolean output satisfies
\[
 b(f(x,y))=\sum_z a_z (-1)^{u(x)^\top A(z)v(y)+p_x(z)+q_y(z)}.
\]
The coefficients \(a_z\) can be any real numbers. `quadratic_phase` proves
\[
  \operatorname{rank}_{\mathbb R}(b\circ f)\le 2^{k+s},
  \qquad D(f)\le 5(1+k+s)^2.
\]
`phase_rank` uses only the rank bound at each point and works for arbitrary weights even if the sum is not two-valued. `phase_protocol` gives the more precise bit count
\[
 (k+1)(s+2)+k(8s+2k).
\]
`record_unique` and `recover_quadratic` recover the entire exponent before computing the final output. A normalized first difference of the matrix is a linear pencil with rank at most \(4s\), so each of its \(k\) lists costs at most \(8s+2k\). The base value and the \(k\) unit-vector evaluations cost \(s+2\) each. The formal degree condition includes arbitrary affine terms. `poly_quadratic` checks it directly for ordinary quadratic expressions.

The rank estimate goes in one direction. If cancellation lowers the actual real rank \(r\) far below \(2^{k+s}\), these estimates alone give no quadratic bound in \(\log(2r)\).

## A stronger compression bound

`average_compression` applies over any field to an additive family \(A_i:X\to Y\) indexed by a finite group. There are subspaces \(W,Z\) with \(A_iW\subseteq Z\) for all \(i\), and
\[
 \operatorname{codim} W+\dim Z\le 2\,\mathbb E_i\operatorname{rank} A_i.
\]
This gives \(2s\) in `matrix_compression`, improving the note's \(4s\). Here is the proof in `Average.lean`. Start at \(U=X,V=0\). If \(AU\nsubseteq V\), set \(U'=U\cap A^{-1}V\), \(V'=V+AU\). The dimension lost in the domain equals the gain in the codomain. For \(P=V+BU,\ Q=V+(A+B)U\),
\[
 V+BU'\subseteq P\cap Q,\qquad V'+BU\subseteq P+Q .
\]
Average the resulting dimension inequality over \(B\). Translation by \(A\) preserves the average. Thus at least one of \((U',V),(U,V')\) does not increase
\[
 \operatorname{codim} U+\dim V+2\,\mathbb E_B(\dim(V+BU)-\dim V).
\]
Keep that move and recurse. Termination follows from the strict decrease of \(\dim U+\operatorname{codim}V\).

`strict_compression` sharpens the bound to \(2s-1\) for \(s>0\), since the family includes zero. `sharp` gives matching examples at \(s=2^k\). Index the diagonal by the nonzero vectors \(w\in\mathbf F_2^{k+1}\), with \(A(z)_{ww}=z\cdot w\). At most half the vectors are active at any fixed \(z\), yet every coordinate is active somewhere. For any compression, \(\dim W\le\dim Z\). To see this, choose a coordinate where \(W\) is nonzero, find a matrix active there, and intersect both spaces with the coordinate hyperplane. Both dimensions drop by one, and the reduced pair is still a compression. Induction gives the claim. Thus compression must pay all \(2^{k+1}-1\) dimensions.

`compress` also gives the \(4s\) bound for possibly infinite additive families that contain zero and are closed under addition. It uses a separate descent without averaging.

## Audit of the output convention

In the section *Recovering a vector of bilinear forms*, the draft claims that sending one vector for \(m\) extra bits lets both parties know the whole list. This fails for a public output. The corrected guarantees are as follows.

| Output | Theorem | Upper bound |
|---|---|---|
| Two private additive shares | `share_recovery` | \(2s\) |
| Bob alone recovers the list | `bob_recovery` | \(2s+m\) |
| Both parties recover the list | `list_recovery` | \(2s+2m\) |

`readout_lower` tests \(A_i=e_0e_i^\top-e_ie_0^\top\). Every pencil evaluation has rank at most two. Fixing both zeroth coordinates to one leaves the vector \(y-x\). Every nonempty monochromatic rectangle is a singleton, so a public-output protocol needs at least \(2m\) bits. `readout_counterexample` refutes even the original total \(4s+m\) for \(m\ge9\). The correction preserves the draft's asymptotic Boolean result.

## Further checks and extensions

* `recover_any` and `phase_any` give \(5\cdot 2^{d-1}(k+1)^{d-1}(k+s+1)\) bits at every degree \(d\ge1\) using directional differences. `Degree.polynomial` covers sums of squarefree monomials, and `degree_two` identifies the recursive and quadratic definitions at degree two.
* `quadratic_lower` uses \(A(z)=zz^\top\otimes I_s\) to force \(ks\) bits for recovery of the entire exponent, even if Bob alone needs the result. `power_lower` uses \(d\) blocks of \(m\) parameters and a rank-one matrix of monomials to force \(m^d\) bits. Both reductions use binary inner product and the full rank of its Walsh matrix. These lower bounds concern recovery of the entire function of \(z\). They do not apply to an arbitrary Boolean postprocessing.
* `forced_collision` tests an expansion over all binary rows and a set of columns of density at least \(2^{-d}\), with at most \(2^k\) terms. Coefficients may vary by column. If the expansion is sign-valued, every pair \(i\ne j\) staying active throughout those columns has another unordered pair \(p,q\), possibly \(p=q\), satisfying \(\operatorname{rank}(A_i+A_j-A_p-A_q)\le2k+d\). The proof squares the expansion, applies Walsh orthogonality, and counts the kernels covering the tested columns.
* `one_frequency` and `full_shift_protocol` give a stronger conclusion when the exponents include every linear and quadratic shift of a single base function. The vectors of linear and quadratic monomials have unique sums of distinct pairs. The squared sign identity then forces exactly one nonzero weight, equal to \(1\) or \(-1\). Communication costs at most \(s+2\) bits without any degree assumption on the matrix. `full_of_private` gives a sufficient condition on one party's available offsets.
