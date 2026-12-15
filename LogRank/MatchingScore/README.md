# Three edges per unit of score range

This directory formalizes the certificate step in `lower/matching-evaluation.md`.
The proof uses the perfect matching polytope description directly. Its only
geometric input in `Matching.certificate_three` is the explicit equivalence
between admissible fractional matchings and the convex hull of the vectors
of perfect matchings. The proof handles parallel edges, empty vertex sets
and the case $b=0$.

For a fixed perfect matching $M$, suppose every matching containing
$A\subseteq M$ scores at least $k$. Subtract $k$ from each objective
coefficient indexed by $A$. Apart from a constant, this adds a penalty
of $k$ per missing edge. The resulting objective has the same lower
bound on every matching, since scores are nonnegative. `Raise.penalty`
extends that inequality to the whole polytope.

Suppose every subset of at most three edges of $M$ occurs in a matching
containing $A$ with score $k$. Take the barycenter of all such
minimizers. Every inequality tight at the barycenter is tight at $M$.

* A zero coordinate rules out the corresponding singleton.
* If an odd cut has value one at the barycenter, each minimizer crosses it
  exactly once. Three crossing edges of $M$ would violate this. Parity
  then gives exactly one crossing edge.

Thus the segment from $M$ to the barycenter extends a positive distance
beyond the barycenter by `Matching.move`. A score strictly above $k$
would put the extrapolated point below the global lower bound. This proves
`Raise.minimize`. In contrapositive form, `Raise.step` increases the
lower bound by one with at most three new edges. Integrality suffices
for this increment, with no restriction on the real coefficients.

Iterating up to the target score gives `Raise.lower`. Applying it to
both the score and its complement gives `Matching.certificate_three`
with at most $3b$ edges total. `Matching.certificate` exports the
requested weaker bound $6b$.
