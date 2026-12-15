# Consequences of the scale bound

[Main](Main.lean) takes [ScaleBound](../../Challenge.lean) as its only communication hypothesis. All conclusions hold for every finite input size, every injective real encoding of the two answers and every joint law on the inputs, subject to the rank conditions below.

- `large_rank` gives the ordinary iterated-logarithm form for **r ≥ 4**. Its cost is at most exp(C log r exp(−c √(log log r))).
- `strict` gives cost strictly below r^(1/(log log r)^A) at all sufficiently large ranks, for every fixed real A.
- `little_o_with` gives cost strictly below ε r^(δ/(log log r)^A) at all sufficiently large ranks. Both ε and δ can be any positive reals. The special cases δ = 1 and ε = 1 are `little_o` and `gain`.
- In each case a communication bound B also gives a monochromatic rectangle of probability at least 2^(−B). The threshold rank is independent of the matrix, encoding and law.

[Rate](Rate.lean) proves the limit of the ratio and Mathlib's little-o comparison `rate_isLittleO` for the scalar bound. With t = √(log log r), the exponent gain follows from t^(2A) exp(−ct) → 0. Halving the comparison exponent then gives the ratio limit.

[Matrices](Matrices.lean) gives `zero_one` and `sign_bound` for literal real matrices at **all** ranks using their own `Matrix.rank`. The simultaneous theorem `two_values` permits any two distinct real entries a and b, with one pair of constants. The protocol reports whether the entry equals b. The rectangle is monochromatic in the original matrix and both sides are nonempty.
