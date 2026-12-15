# From one append step to one table for every test

[Spec](Spec.lean) states the one-step hypothesis `AppendStatement`.
At each state G, the number Φ(G,σ) lies between zero and χ(σ).
It may depend on the second encoder. The transition from G to W
depends only on G and the first encoder.

[Main](Main.lean) applies the simultaneous table selection theorem
at G to all test certificates. It then uses induction at W for the
remaining steps. [Mix](Mix.lean) gives the first selected table weight
1/m and the remaining mean weight (m−1)/m. Convexity gives information
cost at most bill(G) + (m−1)χ(ρ)/2.

For every s > 0 the first-step loss is bounded by
(Φ(G,σ)−Φ(W,σ))/s + s/2. Adding the bound for the remaining steps
cancels Φ(W,σ). Consequently m times the loss is at most
Φ(G,σ)/s + ms/2. Optimizing in s and using the same table for T and
−T gives the two-sided bound √(2χ(σ)/m).
