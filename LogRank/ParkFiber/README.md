# Divergence on a fixed sum

Import `LogRank.ParkFiber.Main` and apply `Park.fixed_sum hb Y hY X h`.
Here $X$ is an arbitrary law, $Y$ is a strictly positive noise law, and
the two signal levels are $a$ and $h-a$ with $a$ drawn from $X$.
For two independent noises $y,z$ drawn from $Y$, the conclusion is

$$
 H(a)-H(a\mid a+y,a+z)+D_{Y*Y}(h)
 \le \mathbb E_a[D_Y(a)+D_Y(h-a)].
$$

The function $D_Y(a)$ is `LogRank.Dyadic.D Y a`, the divergence of
the translated law from $Y$. Entropies and divergences use natural
logarithms.

[Channel](Channel.lean) computes the output entropy using recovery of
both noises from the signal and both marks. [Main](Main.lean) applies the
chain rule for relative entropy with reference law $Y\otimes Y$. The sum
of the marks is the fixed signal $h$ plus noise of law $Y*Y$, so projecting
to that sum gives the lower bound for the residual divergence.

The intermediate `Park.fixed_sum_general` holds in any finite abelian
group with the second observation written as $h-a+z$. In exponent two,
translation by $h$ gives the displayed form.
