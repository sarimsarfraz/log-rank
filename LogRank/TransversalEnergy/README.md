# A parity bound for the shadow of the maximal monomials

[Spec](Spec.lean) gives three statements in `LogRank.Transversal`.
[Seven](Seven.lean) imports all the proofs.

* `maximal_bound` gives the usual upper bound `4^(d−1)` on the
  number of degree-d monomials of a two-valued polynomial of degree
  at most d, for positive d.
* `shadow_bound` strengthens that bound when a designated family
  of degree-d monomials meets smaller sets with odd multiplicity.
* `seven` rules out full transversal support on any d disjoint
  triples for **1 ≤ d ≤ 7**. Coefficient signs and magnitudes are
  unrestricted, and other degree-d monomials are allowed.

Only the subcube on the stated variables matters. The supplied real
coefficients are in the square-free bit basis. The theorem covers both
conventions for Boolean outputs, and any pair of real output values.

## Proof

[Integral](Integral.lean) applies an affine transformation of the
outputs to obtain a polynomial taking values zero and one. Alternating
differences make its bit coefficients b integral. Every nonconstant
nonzero coefficient stays nonzero. For a set U of variables define

```
a(U) = ∑_{W ⊇ U} 2^(d−|W|) b(W).
```

These are the Walsh coefficients in the characters `2x−1`, multiplied
by `2^d`. The nonzero summands have nonnegative exponents. In
particular `a(U) = b(U)` for degree-d sets. [Parseval](Parseval.lean)
expands the squares, groups pairs by union and uses Booleanity to give
`∑ a(U)² = 2^d a(∅)`. Completing the square bounds the sum over
nonempty U by `4^(d−1)`.

[Parity](Parity.lean) proves that `∑_{U ⊇ V} a(U)` is divisible by
`2^(d−|V|)` for every V of size at most d. Indeed each W contributes
either zero or `2^(|W|−|V|) 2^(d−|W|) b(W)`.
In particular the sum of the squares over the same U is even whenever
`|V| < d`.

Let E be any designated family of nonzero degree-d terms. Assign each
U a cost `a(U)²` on E and `3 a(U)²` outside E. For a fixed V of
positive size below d let m(V) count its extensions in E. The total
cost over extensions is even and at least m(V). Each individual
positive increment above this count is at least three. On E it takes
a square from one to at least four. Outside E it is three times a
nonzero square. Thus every odd m(V) incurs a surcharge of at least
three.

[Shadow](Shadow.lean) sums over a family H of k-subsets, where
`0 < k < d`. Suppose each set outside E of size at most d contains
at most B members of H. Counting incidences in the other order gives

```
∑_{V ∈ H} (m(V) + 3 · (m(V) mod 2)) ≤ max(choose(d,k), 3B) · 4^(d−1).
```

## Application to triples

Take E to be the full family of transversals of d disjoint triples.
For d at least two take H to consist of all partial transversals
omitting one triple. Every member of H has exactly three extensions,
and every member of E contains d such faces. [Triples](Triples.lean)
proves that any other set of size at most d contains at most two
members of H. In the only nontrivial case, a set of size d containing
a partial transversal has a duplicated triple. Each of its faces
must omit one of the two labels from that triple.

The resulting necessary condition is

```
2 · d · 3^d ≤ max(d,6) · 4^(d−1).
```

This fails for every d from two through seven. For d equal to one the
ordinary bound allows at most one degree-one term. The argument needs
Booleanity, so a sign tensor satisfying only the opposite-corner box
equations does not contradict it. For d at least eight this numerical
test alone does not rule out full transversals.
