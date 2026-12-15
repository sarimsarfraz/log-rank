# Entropic projection in exponent two

Import `LogRank.Marton.Main` for `LogRank.Marton.project hb p`. For a law
$p$ on a finite abelian group with $g+g=0$, the theorem gives a subgroup
$V$ such that

$$
 H(p \bmod V)\le 12\bigl(H(p*p)-H(p)\bigr),
 \qquad \log |V|\le 13 H(p).
$$

The convolution uses independent draws. All entropies are in nats.
The proof includes laws with zero masses and the trivial group.

## Argument

The method uses the variational argument and conditional entropic
Balog–Szemerédi–Gowers inequality of
[Gowers, Green, Manners and Tao](https://arxiv.org/abs/2311.05762),
with the four-sample comparisons of
[Liao](https://arxiv.org/abs/2404.09639). The Lean proof uses the project's
finite laws throughout. It treats the two penalty terms symmetrically and
uses a single crossed-sum comparison at the last step.

1. [Chain](Chain.lean), [Submod](Submod.lean) and [Pair](Pair.lean)
   establish the chain rule, submodularity and independence on product
   fibers. Entropy comparisons need reconstruction only on the support.
2. [Copy](Copy.lean) samples two conditionally independent copies sharing
   an observation. [Square](Square.lean) proves `bsg` by controlling the
   crossed sum using both decompositions of the common sum.
3. [Score](Score.lean) defines $d(x,y)=H(x*y)-(H(x)+H(y))/2$.
   [Minimum](Minimum.lean) minimizes $10d(x,y)+d(p,x)+d(p,y)$ on the
   product of two closed simplices. Continuity holds up to their boundaries.
4. [Four](Four.lean) conditions the first entries in two independent
   rows on their respective row sums. [Lines](Lines.lean) permutes the
   draws and identifies the entropies of the resulting observations.
   [Descent](Descent.lean) compares two unconditional pairs of sums, two
   pairs conditioned on independent sums, and one pair conditioned on a
   shared total and diagonal. The five bounds imply `Optimal.zero`.
5. [Stabilizer](Stabilizer.lean) shows that zero growth under convolution
   forces every translate of the second law by a point in the support of
   the first to agree. Thus the first law lives in one coset of the
   translation stabilizer of the second. Each mass of the second law is
   at most the reciprocal of the stabilizer size.
6. [Main](Main.lean) shows that adding the first law preserves the
   quotient observation and contributes at least its own entropy.
   Testing the minimum at $(p,p)$ gives both stated constants.
