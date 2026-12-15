# One scalar boundary argument

[The estimate](Main.lean) works on 0 ≤ Re z ≤ 1/2. Write F for the
energy function and g for the test function. Both are entire and bounded
on this strip. Suppose F(0) = 1 and Re F′(0) ≥ −s² with s > 0.

At each edge point z there is a real a with

$$
|g(z)-a|^2 \le 2(1-\operatorname{Re}F(z)).
$$

On the second edge the two real values for z and its conjugate must
average at most B. There is no corresponding bound on the first edge.
Then Re g(0) ≤ B + 2s.

For the proof, form

$$
P(z)=s z (g(z)-B)+F(z)-1-s^2(z-z^2).
$$

On the two edges, Re(z−z²) = |z|². Inside the strip the left side is at
least |z|². [The quadratic term](Barrier.lean) absorbs the errors from
replacing g with the real values and bounds Re P from above. At the
first edge Re(z(a−B)) vanishes. At the second edge the sum of this
term at conjugate points is nonpositive.

Apply [the maximum principle](Maximum.lean) to the exponential of
P(z) plus the conjugate of P at the reflected point. Its modulus is
at most one on both edges, and P(0) = 0. The right derivative of Re P
at zero is therefore nonpositive, giving the conclusion.

This proof uses neither a Poisson integral with a singular boundary
weight nor a contour through a pole. It compares each test against
a bound on symmetric pairs of reference scores. The joint choice of a
probability law for all tests is a separate convexity question.
