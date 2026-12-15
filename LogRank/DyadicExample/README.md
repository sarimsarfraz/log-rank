# A dyadic price that fails both kernel tests

[The example](Main.lean) uses the group with elements 0, x, y and
t = x + y, where x and y are the standard basis of the binary plane.
Give those elements masses (9, 4, 4, 1)/18 in that order.

For masses a, b, c, d in this order put p = a + d − b − c and
q = bc − ad. Both are positive here. Under [convolution with
itself](Plane.lean) the new values are

$$
 p'=p^2,\qquad q'=2q(a^2+d^2-b^2-c^2).
$$

The last factor equals p(a+b+c+d) + 2q, so both inequalities
persist at every dyadic time. [The translated divergences](Gap.lean)
satisfy

$$
 D_t-D_x-D_y=p\log(bc/(ad))>0.
$$

Hence every nonempty dyadic average gives k(x,y) > 1. This violates
the upper comparison in the splitting test. On the overlap for shift
x, the contrast supported on 0 and y with values +1 and −1 gives
a strictly negative quadratic form. It also excludes negative type.

This is a counterexample to inferring the tests from full support
and dyadic averaging. It makes no claim that this law minimizes
the noise objective or passes subgroup regularity. The
[conditional implication](../DyadicMoments/Reduction.lean) uses
these extra hypotheses.
