# Entropy after two observations

All laws are finite and entropy uses natural logarithms. For independent
inputs with laws $X,W$, the quantity `Park.inter X W` is $H(X\mid X+W)$.
The two noise samples below are independent of each other and of the input.

## Results

- [Main](Main.lean) proves `Park.two`. Suppose every law $U$ satisfies
  $H(U\mid U+W_j)\le H(U)/4+\varepsilon$ for the sums $W_j$ of $j<T$
  independent copies of $Y$, with $T>0$. Then
  $H(X\mid X+Y,X+Z)\le 4\varepsilon+4H(X)/T$ for iid noise $Y,Z$.
- The same module proves `Park.two_support`. Replace $1/4$ by any
  $\theta<1/2$ and restrict the hypothesis to $U$ supported inside the
  support of $X$. The bound becomes
  $(\varepsilon+H(X)/T)/(1/2-\theta)$.
- [Conditional](Conditional.lean) proves `Park.two_conditional` for
  arbitrary side information $F$ coupled with $X$. The input entropy in
  the numerator becomes $H(X\mid F)$.
- [Marks](Marks.lean) proves `Park.two_marks` and
  `Park.two_marks_support` for arbitrarily coupled inputs $A,B$ and
  $Q=A+B$. Writing $L_Y(X)=H(X\mid X+Y)$, the first conclusion is

$$
 L_Y(A)+L_Y(B)
 \le I(A;B)+H(A\mid Q,A+Y,A+Z)+L_{Y+Z}(Q).
$$

The second conclusion substitutes the conditional estimate for the middle
term. Only the results on two marks assume $g+g=0$.

## Proof

[Exchange](Exchange.lean) uses a posterior copy of the whole experiment
at the observed pair of sums. Write $A$ for the original input and $B,C,D$
for the copy of the input and its two noise samples. The entropy
$v=H(A\mid B)$ dominates the original two-observation loss.
[Noise](Noise.lean) applies the hypothesis on each posterior of $B$ given
$A$. [Pair](Pair.lean) shows that $H(A\mid B,C)+H(A\mid B,D)\ge v$
and compares each of the two marked sums to $B$ with fresh noise.
[Step](Step.lean) averages those comparisons. The gain from one more
noise sample is at least $(1/2-\theta)v-\varepsilon$.
Summing over $j<T$ proves the claims in [Main](Main.lean).

For coupled inputs, [MarkedSum](MarkedSum.lean) uses two facts.
The noisy marks reveal their sum, and the marks together with $A,Q$
recover both original inputs and both noise samples. Given $Q$ in a
group of exponent two, adding $Q$ to the second mark changes $B+Z$
into $A+Z$. This reduces the remaining conditional term to the same
two-observation problem.
